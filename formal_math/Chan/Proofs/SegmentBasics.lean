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
import Chan.Proofs.SymmetryBasics

/-! # 线段基础性质

本文件收录线段层的辅助定义与定理，主题包括线段笔数奇偶性、候选分界与第二特征标准栈、不同起点的切点、非主配置的燃料无关性与破坏后继关系、笔层三笔重叠、已确认线段的极值位置，以及确认时钟与各类延迟读数。
主配置下破坏与后继线段关系的带严格正宽前提版本在 `Chan.Proofs.SegmentBasicsMain`，不带该前提时的否证见证在 `ChanTest.SegmentBasicsMainRefutation`。 -/

namespace Chan.Proofs.SegmentBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.PenBasics Chan.Proofs.SegLand

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

/-! ## 辅助定义：价格序前提、特征栈与延迟读数 -/

/-- 价格类型 `P` 中存在三个严格递增的值 `p₀ < p₁ < p₂`。 -/
def fm33HasThreeOrdered (P : Type u) [LinearOrder P] : Prop :=
  ∃ p₀ p₁ p₂ : P, p₀ < p₁ ∧ p₁ < p₂

/-- 价格类型 `P` 中存在严格递增的无穷序列 `f : Nat → P`（`StrictMono f`）。 -/
def fm33HasInfiniteAsc (P : Type u) [LinearOrder P] : Prop :=
  ∃ f : Nat → P, StrictMono f

/-- 区间列表中任意相邻两项均无包含关系。 -/
def fm33InclusionFreeBars (bs : List (Bar P)) : Prop :=
  bs.IsChain fun a b => ¬ hasInclusion a b

/-- 区间列表中不存在相邻三项构成指定方向 `d` 的分型（向上对应顶分型，向下对应底分型）。 -/
def fm33NoTurnInBars (d : Dir) (bs : List (Bar P)) : Prop :=
  ∀ i (h : i + 2 < bs.length),
    classifyTriple bs[i] bs[i + 1] bs[i + 2] ≠ some (if d = .up then .top else .bottom)

/-- 将一列笔中与段方向 `d` 相同的笔依次按反方向 `d.flip` 压入第二特征标准栈（入栈元素 `penSpan` 以 `0..0` 占位），返回从旧到新排列的标准列；无匹配笔时返回空表。 -/
def fm33Case2SecondStack (d : Dir) (ps : List (Pen P)) : List (FeatureElem P) :=
  (ps.foldl (fun (st : List (FeatureElem P)) (p : Pen P) =>
    if p.dir = d then pushFeature d.flip ⟨p.range, ⟨0, 0, Nat.le_refl _⟩⟩ st else st) []).reverse

/-- 笔列级主配置追踪：沿 `segmentTrace.walkMain` 的相同步进递归，仅保留已确认段并附带累积确认笔全局下标（在原笔列中的零基下标，
取前段累积确认下标与本段首次确认前缀末笔全局下标的较大值）；无已确认段时返回空表，映射回原笔列的切片不成段时跳过该项。 -/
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

/-- 笔列级主配置读数：返回累积确认笔全局下标恰为 `i` 的已确认段列表，无匹配时返回空表。 -/
def fm33PenConfirmedAtClock (start : Nat) (h : History (Pen P)) (i : Nat) : List (Segment P) :=
  ((fm33ConfirmedWithClock h start).filter fun p => p.2 == i).map Prod.fst

/-- 笔列级主配置读数：统计累积确认笔全局下标不大于 `i` 的已确认段数，无匹配时返回 `0`。 -/
def fm33PenConfirmedCountUpToClock (start : Nat) (h : History (Pen P)) (i : Nat) : Nat :=
  ((fm33ConfirmedWithClock h start).filter fun p => decide (p.2 ≤ i)).length

/-- 合并 K 线级主配置读数：经 `parsePens r h tie` 取笔后，返回累积确认笔终点中心合并下标恰为 `i` 的已确认段列表；
`pens[cIdx]?` 越界项滤除，无匹配时返回空表。 -/
def fm33MergedConfirmedAtClock (r : PenRule) (tie : PenTiePolicy) (start : Nat)
    (h : History (MergedBar P)) (i : Nat) : List (Segment P) :=
  let pens := parsePens r h tie
  ((fm33ConfirmedWithClock pens start).filter fun (_, cIdx) =>
    match pens[cIdx]? with
    | some q => q.stop.pivot.center == i
    | none => false).map Prod.fst

/-- 合并 K 线级主配置读数：经 `parsePens r h tie` 取笔后，统计累积确认笔终点中心合并下标不大于 `i` 的已确认段数；
`pens[cIdx]?` 越界项不计，无匹配时返回 `0`。 -/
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

/-- 原始 K 线级主配置读数：归并取笔后，返回累积确认笔终点中心合并项原始来源末端恰为 `i` 的已确认段列表；`pens[cIdx]?` 越界项滤除，无匹配时返回空表。 -/
def fm33RawConfirmedAtClockEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (start : Nat) (h : History (Bar P)) (i : Nat) : List (Segment P) :=
  let pens := parsePens r (klineNormalize policy h) tie
  ((fm33ConfirmedWithClock pens start).filter fun (_, cIdx) =>
    match pens[cIdx]? with
    | some q => q.stop.pivot.middle.source.last == i
    | none => false).map Prod.fst

/-- 原始 K 线级主配置读数：归并取笔后，统计累积确认笔终点中心合并项原始来源末端不大于 `i` 的已确认段数；`pens[cIdx]?` 越界项不计，无匹配时返回 `0`。 -/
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

/-- 原始 K 线级归并去末项主配置读数：先对 `klineNormalize policy h` 去掉末项再取笔，返回累积确认笔终点右翼合并项原始来源末端恰为 `i` 的已确认段列表；
`pens[cIdx]?` 越界项滤除，无匹配时返回空表。 -/
def fm33RawSettledConfirmedAtRightEnd (policy : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat) : List (Segment P) :=
  let pens := parsePens r (klineNormalize policy h).dropLast tie
  ((fm33ConfirmedWithClock pens start).filter fun (_, cIdx) =>
    match pens[cIdx]? with
    | some q => q.stop.pivot.right.source.last == i
    | none => false).map Prod.fst

/-- 原始 K 线级归并去末项主配置读数：先对 `klineNormalize policy h` 去掉末项再取笔，统计累积确认笔终点右翼合并项原始来源末端不大于 `i` 的已确认段数；
`pens[cIdx]?` 越界项不计，无匹配时返回 `0`。 -/
def fm33RawSettledConfirmedCountUpToRightEnd (policy : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (start : Nat) (h : History (Bar P)) (i : Nat) : Nat :=
  let pens := parsePens r (klineNormalize policy h).dropLast tie
  ((fm33ConfirmedWithClock pens start).filter fun (_, cIdx) =>
    match pens[cIdx]? with
    | some q => decide (q.stop.pivot.right.source.last ≤ i)
    | none => false).length

/-- 笔列级主配置读数：返回半开右端笔下标（`firstPen + 3 + more.length`）恰为 `i` 的已确认段列表，无匹配时返回空表。 -/
def fm33PenConfirmedEndingAt (start : Nat) (h : History (Pen P)) (i : Nat) : List (Segment P) :=
  (segmentTrace .main h start).filter fun s =>
    s.endedBy.isSome && s.firstPen + 3 + s.more.length == i

end

/-! ## 全配置每段笔数为奇数 -/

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

/-! ## 先越过转折点的候选不复活与无缺口并列正控 -/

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

/-- 对任意配置 `cfg`，若前段 `before` 标准特征列末项为 `l` 且与 `f` 无特征缺口、对应无缺口观察器（主配置为 `observeBreakMain`，
非主配置为 `observeBreak`）在 `pre` 上返回 `none`、
当 `cfg ≠ .main` 且 `cfg.breakConfirm = .anyThreePens` 时满足 `pre.length ≤ 1`，
且笔 `p` 满足 `advances d f.start.pivot.extreme p.stop.pivot.extreme = true`，
则对任意后继笔列 `ext` 有 `segmentBreak cfg d before (f :: (pre ++ p :: ext)) = none`。 -/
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

/-- 全配置、涵盖有缺口与无缺口两种情况的一般不复活：在候选分界 `before` 与 `f` 上，
若 `segmentBreak cfg d before (f :: (pre ++ [p])) = none`，
且 `p` 的终点沿原段方向 `d` 严格越过 `f.start.pivot.extreme`，
则对任意追加笔列 `ext` 仍有 `segmentBreak cfg d before (f :: (pre ++ p :: ext)) = none`。 -/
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

/-- 全配置无缺口并列正控：在满足无缺口入口条件（前段标准特征末项为 `l`、后侧前三笔 `f`、`s`、`t` 方向依次为非 `d`、`d`、非 `d` 且区间共交、
左邻推进且 `l` 与 `f` 无特征缺口）的 `f :: s :: t :: rest` 上，
若 `s.stop.pivot.extreme = f.start.pivot.extreme`、
`t.start.pivot.extreme = f.start.pivot.extreme`、
`t.stop.pivot.extreme` 不沿 `d` 严格越过 `f.start.pivot.extreme` 且沿 `d.flip` 严格越过 `f.stop.pivot.extreme`，
则对任意配置 `cfg` 有 `segmentBreak cfg d before (f :: s :: t :: rest) = some .noGap`。 -/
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

/-! ## 离散价格格 `Fin (M + 1)` 上无反分型特征栈有界与未决链无界族 -/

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

/-- 在有限离散价格格 `Fin (M + 1)` 上，
任意无相邻包含（`fm33InclusionFreeBars`）且不含方向 `d` 分型（`fm33NoTurnInBars d`）的区间列 `bs`，其长度不超过 `2 * M + 1`。 -/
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

/-- 在有限离散价格格 `Fin (M + 1)`（`1 ≤ M`）上，对任意满足「凡与 `d` 同向的笔均严格正宽（`p.range.lo < p.range.hi`）」的笔列 `ps`，
若第二特征标准栈 `fm33Case2SecondStack d ps` 的区间列不含方向 `d.flip` 分型，则该栈长度不超过 `2 * M - 1`。
本条仅约束第二特征标准栈尚未出现 `d.flip` 分型这一种未决；
第二种情况候选整体未决在有限格 `Fin 8` 上可任意长，见 `fm33_fin_case2_pending_secondStack_unbounded`。 -/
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

/-! ### 有限格 `Fin 8` 上第二种情况整体未决无界族 -/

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

/-- 有限格 `Fin 8` 上第二种情况候选整体未决的无界族：对任意 `N`，存在共端、双向几何且每笔严格正宽的笔列 `before ++ after`，
满足 `before.length = 3`、`segmentOfPens 0 none before` 为 `some`、`before` 的 `.up` 方向标准特征末项为 `l`、
后侧形如 `f :: s :: t :: rest` 且前三笔区间共交、`advances .up l.range.hi f.start.pivot.extreme = true`、
`l` 与 `f` 有特征缺口、`s :: t :: rest` 中无笔沿 `.up` 越过 `f.start.pivot.extreme`，
对全部配置 `cfg` 有 `segmentBreak cfg .up before after = none`，
且 `N ≤ (fm33Case2SecondStack .up after).length`。 -/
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

/-! ### 稠密序 `ℚ` 上第二种情况未决链无界族 -/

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

/-- 稠密线性序 `ℚ` 上第二种情况未决链无界族：对任意满足 `1 ≤ N` 的自然数 `N`，存在共端且双向几何的笔列 `before ++ after`，
其每笔区间落在闭区间 `[0, 1] ⊂ ℚ` 内（`0 ≤ p.range.lo ∧ p.range.hi ≤ 1`），满足 `before.length = 3`、
`segmentOfPens 0 none before` 为 `some`、`before` 的 `.up` 方向标准特征末项为 `l`、
后侧形如 `f :: s :: t :: rest` 且前三笔区间共交、`advances .up l.range.hi f.start.pivot.extreme = true`、
`l` 与 `f` 有特征缺口、`s :: t :: rest` 中无笔沿 `.up` 越过 `f.start.pivot.extreme`，
对全部配置 `cfg` 有 `segmentBreak cfg .up before after = none`，
且 `(fm33Case2SecondStack .up after).length = N`。 -/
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

/-! ## 非主配置燃料无关确定性、非主配置破坏与后继线段充要关系及笔层三笔重叠引理 -/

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

/-- 非主配置下线段确认破坏与后继反向线段的充要关系：在共端链、双向几何与每笔严格正宽（`∀ p ∈ pens, p.range.lo < p.range.hi`）前提下，
对任意满足 `cfg ≠ .main` 的配置、任意起点 `start` 与 `segmentTrace cfg pens start` 中任意第 `j` 段 `s`，
`s.endedBy.isSome = true` 当且仅当存在第 `j + 1` 段 `s'`，
满足 `s.firstPen + 3 + s.more.length = s'.firstPen` 且 `s.a.dir ≠ s'.a.dir`。 -/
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

/-- 非主配置燃料无关确定性：对任意满足 `cfg ≠ .main` 的配置、任意笔列 `pens`、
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

/-- 笔层三笔重叠充要引理：对满足共端（`penLinks a b`、`penLinks b c`）与双向几何（`∀ d', penGeometry d' [a, b, c]`）的三笔 `a`、
`b`、`c`，
三笔区间有公共交（`overlapsList a.range [b.range, c.range]`）当且仅当向上起头时 `a.start.pivot.extreme ≤ c.stop.pivot.extreme`、
向下起头时 `c.stop.pivot.extreme ≤ a.start.pivot.extreme`。 -/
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

/-- 笔层三笔重叠带前提充分引理：对满足共端（`penLinks a b`、
`penLinks b c`）与双向几何（`∀ d', penGeometry d' [a, b, c]`）的三笔 `a`、`b`、`c`，
若第二笔终点不越过第一笔起点（向上起头时 `a.start.pivot.extreme ≤ b.stop.pivot.extreme`，
向下起头时 `b.stop.pivot.extreme ≤ a.start.pivot.extreme`），
则三笔区间有公共交 `overlapsList a.range [b.range, c.range]`。 -/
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

/-! ## 累积确认时钟与有限延迟读数 -/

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

/-! ## 保序嵌入与笔列序型模拟基础设施 -/

section OrderSim

variable {A : Type*} {B : Type*} [LinearOrder A] [LinearOrder B]

private def PenOrderRel (f : OrderEmb A B) (p : Pen A) (q : Pen B) : Prop :=
  p.dir = q.dir ∧
  f.apply p.start.pivot.extreme = q.start.pivot.extreme ∧
  f.apply p.stop.pivot.extreme = q.stop.pivot.extreme

private def FeatOrderRel (f : OrderEmb A B) (e₁ : FeatureElem A) (e₂ : FeatureElem B) : Prop :=
  e₂.range = mapBarEmb f e₁.range ∧ e₁.penSpan = e₂.penSpan

private def SegOrderRel (f : OrderEmb A B) (s₁ : Segment A) (s₂ : Segment B) : Prop :=
  s₁.firstPen = s₂.firstPen ∧
  s₁.endedBy = s₂.endedBy ∧
  s₁.a.dir = s₂.a.dir ∧
  s₁.more.length = s₂.more.length ∧
  List.Forall₂ (PenOrderRel f) (s₁.a :: s₁.b :: s₁.c :: s₁.more) (s₂.a :: s₂.b :: s₂.c :: s₂.more)

private theorem emb_lt_iff' (f : OrderEmb A B) (x y : A) : f.apply x < f.apply y ↔ x < y := by
  constructor
  · intro h
    exact lt_of_not_ge fun hle => not_le_of_gt h ((f.le_iff y x).mpr hle)
  · intro h
    exact lt_of_not_ge fun hle => not_le_of_gt h ((f.le_iff y x).mp hle)

private theorem emb_eq_iff' (f : OrderEmb A B) (x y : A) : f.apply x = f.apply y ↔ x = y :=
  (Chan.Proofs.SymmetryBasics.emb_injective f).eq_iff

private theorem emb_min' (f : OrderEmb A B) (x y : A) : f.apply (min x y) = min (f.apply x) (f.apply y) := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left ((f.le_iff x y).mpr h)]
  · have h' : y ≤ x := le_of_not_ge h
    rw [min_eq_right h', min_eq_right ((f.le_iff y x).mpr h')]

private theorem emb_max' (f : OrderEmb A B) (x y : A) : f.apply (max x y) = max (f.apply x) (f.apply y) := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, max_eq_right ((f.le_iff x y).mpr h)]
  · have h' : y ≤ x := le_of_not_ge h
    rw [max_eq_left h', max_eq_left ((f.le_iff y x).mpr h')]

private theorem bar_ext' {x y : Bar B} (hlo : x.lo = y.lo) (hhi : x.hi = y.hi) : x = y := by
  cases x; cases y; simp only at hlo hhi; subst hlo; subst hhi; rfl

private theorem PenOrderRel.range {f : OrderEmb A B} {p : Pen A} {q : Pen B}
    (h : PenOrderRel f p q) : q.range = mapBarEmb f p.range := by
  apply bar_ext'
  · simp only [Pen.range, mapBarEmb, ← h.2.1, ← h.2.2, emb_min']
  · simp only [Pen.range, mapBarEmb, ← h.2.1, ← h.2.2, emb_max']

private theorem advances_emb (f : OrderEmb A B) (d : Dir) (x y : A) :
    advances d (f.apply x) (f.apply y) = advances d x y := by
  cases d <;> simp [advances, emb_lt_iff']

private theorem overlaps_emb (f : OrderEmb A B) (a b : Bar A) :
    overlaps (mapBarEmb f a) (mapBarEmb f b) ↔ overlaps a b := by
  simp only [overlaps, mapBarEmb, ← emb_max' f, ← emb_min' f, f.le_iff]

private theorem hullInterval_emb (f : OrderEmb A B) (a : Bar A) (bs : List (Bar A)) :
    hullInterval (mapBarEmb f a) (bs.map (mapBarEmb f)) = mapBarEmb f (hullInterval a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, hullInterval, List.foldl_cons]
    have hjoin : (⟨min (mapBarEmb f a).lo (mapBarEmb f b).lo, max (mapBarEmb f a).hi (mapBarEmb f b).hi,
        le_trans (min_le_left _ _) (le_trans (mapBarEmb f a).ordered (le_max_left _ _))⟩ : Bar B) =
        mapBarEmb f ⟨min a.lo b.lo, max a.hi b.hi, le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩ := by
      apply bar_ext'
      · exact (emb_min' f a.lo b.lo).symm
      · exact (emb_max' f a.hi b.hi).symm
    rw [hjoin]
    exact ih _

private theorem overlapsList_emb (f : OrderEmb A B) (a : Bar A) (bs : List (Bar A)) :
    overlapsList (mapBarEmb f a) (bs.map (mapBarEmb f)) ↔ overlapsList a bs := by
  unfold overlapsList
  have hfold : ∀ (lo hi : A) (l : List (Bar A)),
      (l.map (mapBarEmb f)).foldl (fun acc b => max acc b.lo) (f.apply lo) =
        f.apply (l.foldl (fun acc b => max acc b.lo) lo) ∧
      (l.map (mapBarEmb f)).foldl (fun acc b => min acc b.hi) (f.apply hi) =
        f.apply (l.foldl (fun acc b => min acc b.hi) hi) := by
    intro lo hi l
    induction l generalizing lo hi with
    | nil => exact ⟨rfl, rfl⟩
    | cons b bs ih =>
      simp only [List.map_cons, List.foldl_cons, mapBarEmb]
      rw [← emb_max' f lo b.lo, ← emb_min' f hi b.hi]
      exact ih (max lo b.lo) (min hi b.hi)
  obtain ⟨h1, h2⟩ := hfold a.lo a.hi bs
  change (bs.map (mapBarEmb f)).foldl (fun acc b => max acc b.lo) (f.apply a.lo) ≤
      (bs.map (mapBarEmb f)).foldl (fun acc b => min acc b.hi) (f.apply a.hi) ↔ _
  rw [h1, h2, f.le_iff]

private theorem hasInclusion_emb (f : OrderEmb A B) (a b : Bar A) :
    hasInclusion (mapBarEmb f a) (mapBarEmb f b) ↔ hasInclusion a b := by
  simp only [hasInclusion, Chan.Proofs.SymmetryBasics.mapBarEmb_contains]

private theorem hasFeatureGap_emb (f : OrderEmb A B) {e₁ e₂ : FeatureElem A} {e₁' e₂' : FeatureElem B}
    (h1 : FeatOrderRel f e₁ e₁') (h2 : FeatOrderRel f e₂ e₂') :
    hasFeatureGap e₁' e₂' ↔ hasFeatureGap e₁ e₂ := by
  unfold hasFeatureGap
  rw [h1.1, h2.1, Chan.Proofs.SymmetryBasics.mapBarEmb_gapUp,
    Chan.Proofs.SymmetryBasics.mapBarEmb_gapDown]

private theorem classifyTriple_emb (f : OrderEmb A B) (a b c : Bar A) :
    classifyTriple (mapBarEmb f a) (mapBarEmb f b) (mapBarEmb f c) = classifyTriple a b c := by
  simp only [classifyTriple, Bar.strictDown, Chan.Proofs.SymmetryBasics.mapBarEmb_strictUp]

private theorem pushFeature_orderRel (f : OrderEmb A B) (d : Dir)
    {e₁ : FeatureElem A} {e₂ : FeatureElem B} (he : FeatOrderRel f e₁ e₂)
    {st₁ : List (FeatureElem A)} {st₂ : List (FeatureElem B)}
    (hst : List.Forall₂ (FeatOrderRel f) st₁ st₂) :
    List.Forall₂ (FeatOrderRel f) (pushFeature d e₁ st₁) (pushFeature d e₂ st₂) := by
  induction hst generalizing e₁ e₂ with
  | nil => exact .cons he .nil
  | cons ha hrest ih =>
    rename_i a₁ a₂ r₁ r₂
    simp only [pushFeature]
    have hinc : hasInclusion a₂.range e₂.range ↔ hasInclusion a₁.range e₁.range := by
      rw [ha.1, he.1]; exact hasInclusion_emb f a₁.range e₁.range
    by_cases h : hasInclusion a₁.range e₁.range
    · rw [ite_eq_left h, ite_eq_left (hinc.mpr h)]
      apply ih
      refine ⟨?_, ?_⟩
      · cases d <;> apply bar_ext' <;>
          simp only [mergePair, mapBarEmb, ha.1, he.1] <;>
          first | exact (emb_min' f _ _).symm | exact (emb_max' f _ _).symm
      · cases d <;> simp only [mergePair, ha.2, he.2]
    · rw [ite_eq_right h, ite_eq_right (mt hinc.mp h)]
      exact .cons he (.cons ha hrest)

private theorem featureSeq_orderRel (f : OrderEmb A B) (d : Dir)
    {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    List.Forall₂ (FeatOrderRel f) (featureSeq d ps₁) (featureSeq d ps₂) := by
  unfold featureSeq
  suffices hgo : ∀ (off : Nat) {l₁ : List (Pen A)} {l₂ : List (Pen B)},
      List.Forall₂ (PenOrderRel f) l₁ l₂ →
      List.Forall₂ (FeatOrderRel f)
        ((l₁.zipIdx off).filterMap fun (p, i) => if p.dir ≠ d then some ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ else none)
        ((l₂.zipIdx off).filterMap fun (p, i) => if p.dir ≠ d then some ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ else none) by
    exact hgo 0 hps
  intro off l₁ l₂ hl
  induction hl generalizing off with
  | nil => exact .nil
  | cons hp _ ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons, hp.1]
    split_ifs
    · exact .cons ⟨hp.range, rfl⟩ (ih (off + 1))
    · exact ih (off + 1)

private theorem stdFeatureSeq_orderRel (f : OrderEmb A B) (d : Dir)
    {fs₁ : List (FeatureElem A)} {fs₂ : List (FeatureElem B)}
    (hfs : List.Forall₂ (FeatOrderRel f) fs₁ fs₂) :
    List.Forall₂ (FeatOrderRel f) (stdFeatureSeq d fs₁) (stdFeatureSeq d fs₂) := by
  unfold stdFeatureSeq
  suffices hfold : ∀ {st₁ st₂ : List (FeatureElem A)} {st₁' st₂' : List (FeatureElem B)},
      List.Forall₂ (FeatOrderRel f) st₁ st₁' →
      List.Forall₂ (FeatOrderRel f) st₂ st₂' →
      List.Forall₂ (FeatOrderRel f)
        (st₂.foldl (fun st e => pushFeature d e st) st₁)
        (st₂'.foldl (fun st e => pushFeature d e st) st₁') by
    exact List.forall₂_reverse_iff.mpr (hfold .nil hfs)
  intro st₁ st₂ st₁' st₂' h1 h2
  induction h2 generalizing st₁ st₁' with
  | nil => exact h1
  | cons he _ ih => exact ih (pushFeature_orderRel f d he h1)

private theorem recentFeatureTurn_orderRel (f : OrderEmb A B) (d : Dir)
    {st₁ : List (FeatureElem A)} {st₂ : List (FeatureElem B)}
    (hst : List.Forall₂ (FeatOrderRel f) st₁ st₂) :
    recentFeatureTurn d st₁ = recentFeatureTurn d st₂ := by
  cases hst with
  | nil => rfl
  | cons hc h1 =>
    cases h1 with
    | nil => rfl
    | cons hb h2 =>
      cases h2 with
      | nil => rfl
      | cons ha _ =>
        simp only [recentFeatureTurn, ha.1, hb.1, hc.1, classifyTriple_emb]

private theorem observeBreak_orderRel (f : OrderEmb A B) (d : Dir) (kind : SegTermKind)
    (tip base : A) (i : Nat)
    {s₁ second₁ : List (FeatureElem A)} {s₂ second₂ : List (FeatureElem B)}
    (hs : List.Forall₂ (FeatOrderRel f) s₁ s₂)
    (hsec : List.Forall₂ (FeatOrderRel f) second₁ second₂)
    (ft st : Bool) {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    observeBreak d kind tip base i s₁ second₁ ft st ps₁ =
      observeBreak d kind (f.apply tip) (f.apply base) i s₂ second₂ ft st ps₂ := by
  induction hps generalizing i s₁ s₂ second₁ second₂ ft st with
  | nil => rfl
  | cons hp hrest ih =>
    rename_i p₁ p₂ r₁ r₂
    unfold observeBreak
    dsimp only
    rw [← hp.2.2, advances_emb f d tip p₁.stop.pivot.extreme]
    by_cases hadv : advances d tip p₁.stop.pivot.extreme = true
    · rw [ite_eq_left hadv, ite_eq_left hadv]
    · rw [ite_eq_right hadv, ite_eq_right hadv]
      have hs' : List.Forall₂ (FeatOrderRel f)
          (if p₁.dir ≠ d then pushFeature d ⟨p₁.range, ⟨i, i, Nat.le_refl _⟩⟩ s₁ else s₁)
          (if p₂.dir ≠ d then pushFeature d ⟨p₂.range, ⟨i, i, Nat.le_refl _⟩⟩ s₂ else s₂) := by
        rw [← hp.1]
        by_cases hpd : p₁.dir ≠ d
        · rw [ite_eq_left hpd, ite_eq_left hpd]
          exact pushFeature_orderRel f d ⟨hp.range, rfl⟩ hs
        · rw [ite_eq_right hpd, ite_eq_right hpd]; exact hs
      have hsec' : List.Forall₂ (FeatOrderRel f)
          (if p₁.dir = d then pushFeature d.flip ⟨p₁.range, ⟨i, i, Nat.le_refl _⟩⟩ second₁ else second₁)
          (if p₂.dir = d then pushFeature d.flip ⟨p₂.range, ⟨i, i, Nat.le_refl _⟩⟩ second₂ else second₂) := by
        rw [← hp.1]
        by_cases hpd : p₁.dir = d
        · rw [ite_eq_left hpd, ite_eq_left hpd]
          exact pushFeature_orderRel f d.flip ⟨hp.range, rfl⟩ hsec
        · rw [ite_eq_right hpd, ite_eq_right hpd]; exact hsec
      have hst_step := recentFeatureTurn_orderRel f d.flip hsec'
      generalize hu1 : (if p₁.dir ≠ d then pushFeature d ⟨p₁.range, ⟨i, i, Nat.le_refl _⟩⟩ s₁ else s₁) = u₁
      generalize hu2 : (if p₂.dir ≠ d then pushFeature d ⟨p₂.range, ⟨i, i, Nat.le_refl _⟩⟩ s₂ else s₂) = u₂
      generalize hv1 : (if p₁.dir = d then pushFeature d.flip ⟨p₁.range, ⟨i, i, Nat.le_refl _⟩⟩ second₁ else second₁) = v₁
      generalize hv2 : (if p₂.dir = d then pushFeature d.flip ⟨p₂.range, ⟨i, i, Nat.le_refl _⟩⟩ second₂ else second₂) = v₂
      rw [hu1, hu2] at hs'
      rw [hv1, hv2] at hsec' hst_step
      clear hu1 hu2 hv1 hv2
      have hrev := List.forall₂_reverse_iff.mpr hs'
      generalize hrv1 : u₁.reverse = rev₁ at hrev ⊢
      generalize hrv2 : u₂.reverse = rev₂ at hrev ⊢
      clear hrv1 hrv2
      cases hrev with
      | nil =>
        cases kind
        · dsimp only
          rw [hst_step, ← hp.1, ← hp.2.1, advances_emb]
          simp only [emb_eq_iff' f]
          split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _
        · dsimp only
          rw [hst_step]
          split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _
      | @cons m₁ m₂ t₁ t₂ hm hrev2 =>
        cases hrev2 with
        | nil =>
          cases kind
          · dsimp only
            rw [hst_step, ← hp.1, ← hp.2.1, advances_emb]
            simp only [emb_eq_iff' f]
            split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _
          · dsimp only
            rw [hst_step]
            split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _
        | @cons r₁' r₂' _ _ hr' _ =>
          have hsd : m₂.range.strictDown r₂'.range ↔ m₁.range.strictDown r₁'.range := by
            rw [hm.1, hr'.1]; simp only [Bar.strictDown, Chan.Proofs.SymmetryBasics.mapBarEmb_strictUp]
          have hsu : m₂.range.strictUp r₂'.range ↔ m₁.range.strictUp r₁'.range := by
            rw [hm.1, hr'.1]; simp only [Chan.Proofs.SymmetryBasics.mapBarEmb_strictUp]
          cases kind
          · dsimp only
            rw [hst_step, ← hp.1, ← hp.2.1, advances_emb]
            simp only [emb_eq_iff' f, hsd, hsu]
            split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _
          · dsimp only
            rw [hst_step]
            simp only [hsd, hsu]
            split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _

private theorem observeBreakMain_orderRel (f : OrderEmb A B) (d : Dir) (kind : SegTermKind)
    (tip base : A) (i : Nat)
    {s₁ second₁ : List (FeatureElem A)} {s₂ second₂ : List (FeatureElem B)}
    (hs : List.Forall₂ (FeatOrderRel f) s₁ s₂)
    (hsec : List.Forall₂ (FeatOrderRel f) second₁ second₂)
    (ft st : Bool) {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    observeBreakMain d kind tip base i s₁ second₁ ft st ps₁ =
      observeBreakMain d kind (f.apply tip) (f.apply base) i s₂ second₂ ft st ps₂ := by
  induction hps generalizing i s₁ s₂ second₁ second₂ ft st with
  | nil => rfl
  | cons hp hrest ih =>
    rename_i p₁ p₂ r₁ r₂
    unfold observeBreakMain
    dsimp only
    have hs' : List.Forall₂ (FeatOrderRel f)
        (if p₁.dir ≠ d then pushFeature d ⟨p₁.range, ⟨i, i, Nat.le_refl _⟩⟩ s₁ else s₁)
        (if p₂.dir ≠ d then pushFeature d ⟨p₂.range, ⟨i, i, Nat.le_refl _⟩⟩ s₂ else s₂) := by
      rw [← hp.1]
      by_cases hpd : p₁.dir ≠ d
      · rw [ite_eq_left hpd, ite_eq_left hpd]
        exact pushFeature_orderRel f d ⟨hp.range, rfl⟩ hs
      · rw [ite_eq_right hpd, ite_eq_right hpd]; exact hs
    have hsec' : List.Forall₂ (FeatOrderRel f)
        (if p₁.dir = d then pushFeature d.flip ⟨p₁.range, ⟨i, i, Nat.le_refl _⟩⟩ second₁ else second₁)
        (if p₂.dir = d then pushFeature d.flip ⟨p₂.range, ⟨i, i, Nat.le_refl _⟩⟩ second₂ else second₂) := by
      rw [← hp.1]
      by_cases hpd : p₁.dir = d
      · rw [ite_eq_left hpd, ite_eq_left hpd]
        exact pushFeature_orderRel f d.flip ⟨hp.range, rfl⟩ hsec
      · rw [ite_eq_right hpd, ite_eq_right hpd]; exact hsec
    have hst_step := recentFeatureTurn_orderRel f d.flip hsec'
    generalize hu1 : (if p₁.dir ≠ d then pushFeature d ⟨p₁.range, ⟨i, i, Nat.le_refl _⟩⟩ s₁ else s₁) = u₁
    generalize hu2 : (if p₂.dir ≠ d then pushFeature d ⟨p₂.range, ⟨i, i, Nat.le_refl _⟩⟩ s₂ else s₂) = u₂
    generalize hv1 : (if p₁.dir = d then pushFeature d.flip ⟨p₁.range, ⟨i, i, Nat.le_refl _⟩⟩ second₁ else second₁) = v₁
    generalize hv2 : (if p₂.dir = d then pushFeature d.flip ⟨p₂.range, ⟨i, i, Nat.le_refl _⟩⟩ second₂ else second₂) = v₂
    rw [hu1, hu2] at hs'
    rw [hv1, hv2] at hsec' hst_step
    clear hu1 hu2 hv1 hv2
    have hrev := List.forall₂_reverse_iff.mpr hs'
    generalize hrv1 : u₁.reverse = rev₁ at hrev ⊢
    generalize hrv2 : u₂.reverse = rev₂ at hrev ⊢
    clear hrv1 hrv2
    cases hrev with
    | nil =>
      cases kind
      · dsimp only
        have hstart_eq : (p₂.start.pivot.extreme = f.apply tip) ↔ (p₁.start.pivot.extreme = tip) := by
          rw [← hp.2.1]; exact emb_eq_iff' f _ _
        rw [← hp.1, ← hp.2.2, hst_step]
        simp only [hstart_eq, advances_emb]
        split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _
      · dsimp only
        rw [← hp.2.2, hst_step]
        simp only [advances_emb]
        split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _
    | @cons m₁ m₂ t₁ t₂ hm hrev2 =>
      cases hrev2 with
      | nil =>
        cases kind
        · dsimp only
          have hstart_eq : (p₂.start.pivot.extreme = f.apply tip) ↔ (p₁.start.pivot.extreme = tip) := by
            rw [← hp.2.1]; exact emb_eq_iff' f _ _
          rw [← hp.1, ← hp.2.2, hst_step]
          simp only [hstart_eq, advances_emb]
          split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _
        · dsimp only
          rw [← hp.2.2, hst_step]
          simp only [advances_emb]
          split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _
      | @cons r₁' r₂' _ _ hr' _ =>
        have hsd : m₂.range.strictDown r₂'.range ↔ m₁.range.strictDown r₁'.range := by
          rw [hm.1, hr'.1]; simp only [Bar.strictDown, Chan.Proofs.SymmetryBasics.mapBarEmb_strictUp]
        have hsu : m₂.range.strictUp r₂'.range ↔ m₁.range.strictUp r₁'.range := by
          rw [hm.1, hr'.1]; simp only [Chan.Proofs.SymmetryBasics.mapBarEmb_strictUp]
        cases kind
        · dsimp only
          have hstart_eq : (p₂.start.pivot.extreme = f.apply tip) ↔ (p₁.start.pivot.extreme = tip) := by
            rw [← hp.2.1]; exact emb_eq_iff' f _ _
          rw [← hp.1, ← hp.2.2, hst_step]
          simp only [hstart_eq, advances_emb, hsd, hsu]
          split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _
        · dsimp only
          rw [← hp.2.2, hst_step]
          simp only [advances_emb, hsd, hsu]
          split_ifs <;> first | rfl | exact ih (i + 1) hs' hsec' _ _

private theorem getLast?_orderRel {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) :
    match l₁.getLast?, l₂.getLast? with
    | none, none => True
    | some a, some b => R a b
    | _, _ => False := by
  induction h with
  | nil => trivial
  | cons hab hrest ih =>
    cases hrest with
    | nil => simpa using hab
    | cons _ _ => simpa using ih

private theorem segmentBreak_orderRel (f : OrderEmb A B) (cfg : SegRuleConfig) (d : Dir)
    {b₁ a₁ : List (Pen A)} {b₂ a₂ : List (Pen B)}
    (hb : List.Forall₂ (PenOrderRel f) b₁ b₂) (ha : List.Forall₂ (PenOrderRel f) a₁ a₂) :
    segmentBreak cfg d b₁ a₁ = segmentBreak cfg d b₂ a₂ := by
  unfold segmentBreak
  have hlast := getLast?_orderRel (stdFeatureSeq_orderRel f d (featureSeq_orderRel f d hb))
  cases hl1 : (stdFeatureSeq d (featureSeq d b₁)).getLast? with
  | none =>
    cases hl2 : (stdFeatureSeq d (featureSeq d b₂)).getLast? with
    | none => rfl
    | some l₂ => rw [hl1, hl2] at hlast; exact False.elim hlast
  | some l₁ =>
    cases hl2 : (stdFeatureSeq d (featureSeq d b₂)).getLast? with
    | none => rw [hl1, hl2] at hlast; exact False.elim hlast
    | some l₂ =>
      rw [hl1, hl2] at hlast
      cases ha with
      | nil => rfl
      | @cons f₁ f₂ _ _ hf ha1 =>
        cases ha1 with
        | nil => rfl
        | @cons s₁ s₂ _ _ hs ha2 =>
          cases ha2 with
          | nil => rfl
          | @cons t₁ t₂ r₁ r₂ ht hrest =>
            dsimp only
            have hov : overlapsList f₂.range [s₂.range, t₂.range] ↔ overlapsList f₁.range [s₁.range, t₁.range] := by
              rw [hf.range, hs.range, ht.range]
              simpa using overlapsList_emb f f₁.range [s₁.range, t₁.range]
            have hg1 : (decide (f₁.dir = d) || decide (s₁.dir ≠ d) || decide (t₁.dir = d) ||
                !decide (overlapsList f₁.range [s₁.range, t₁.range])) =
                (decide (f₂.dir = d) || decide (s₂.dir ≠ d) || decide (t₂.dir = d) ||
                !decide (overlapsList f₂.range [s₂.range, t₂.range])) := by
              simp only [hf.1, hs.1, ht.1, hov]
            rw [hg1]
            by_cases h1 : (decide (f₂.dir = d) || decide (s₂.dir ≠ d) || decide (t₂.dir = d) ||
                !decide (overlapsList f₂.range [s₂.range, t₂.range])) = true
            · rw [ite_eq_left h1, ite_eq_left h1]
            · rw [ite_eq_right h1, ite_eq_right h1]
              have hleft : advances d (if d = Dir.up then l₁.range.hi else l₁.range.lo) f₁.start.pivot.extreme =
                  advances d (if d = Dir.up then l₂.range.hi else l₂.range.lo) f₂.start.pivot.extreme := by
                rw [hlast.1, ← hf.2.1]
                cases d <;> simp [mapBarEmb, advances_emb]
              rw [hleft]
              by_cases h2 : (!advances d (if d = Dir.up then l₂.range.hi else l₂.range.lo) f₂.start.pivot.extreme) = true
              · rw [ite_eq_left h2, ite_eq_left h2]
              · rw [ite_eq_right h2, ite_eq_right h2]
                have hlen_b : b₁.length = b₂.length := hb.length_eq
                have hfe : FeatOrderRel f ⟨f₁.range, ⟨b₁.length, b₁.length, Nat.le_refl _⟩⟩
                    ⟨f₂.range, ⟨b₁.length, b₁.length, Nat.le_refl _⟩⟩ := ⟨hf.range, rfl⟩
                have hgap : hasFeatureGap l₂ ⟨f₂.range, ⟨b₂.length, b₂.length, Nat.le_refl _⟩⟩ ↔
                    hasFeatureGap l₁ ⟨f₁.range, ⟨b₁.length, b₁.length, Nat.le_refl _⟩⟩ :=
                  hasFeatureGap_emb f hlast ⟨hf.range, by simp [hlen_b]⟩
                simp only [hgap, ← hlen_b, ← hf.2.1, ← hf.2.2]
                by_cases hgp : hasFeatureGap l₁ ⟨f₁.range, ⟨b₁.length, b₁.length, Nat.le_refl _⟩⟩
                · simp only [hgp, ite_true]
                  by_cases hmain : cfg = .main
                  · rw [ite_eq_left hmain, ite_eq_left hmain]
                    exact observeBreakMain_orderRel f d .secondFractal
                      f₁.start.pivot.extreme f₁.stop.pivot.extreme (b₁.length + 1)
                      (.cons hfe .nil) .nil false false (.cons hs (.cons ht hrest))
                  · rw [ite_eq_right hmain, ite_eq_right hmain]
                    simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
                    exact observeBreak_orderRel f d .secondFractal
                      f₁.start.pivot.extreme f₁.stop.pivot.extreme (b₁.length + 1)
                      (.cons hfe .nil) .nil false false (.cons hs (.cons ht hrest))
                · simp only [hgp, ite_false]
                  by_cases hmain : cfg = .main
                  · rw [ite_eq_left hmain, ite_eq_left hmain]
                    exact observeBreakMain_orderRel f d .noGap
                      f₁.start.pivot.extreme f₁.stop.pivot.extreme (b₁.length + 1)
                      (.cons hfe .nil) .nil false false (.cons hs (.cons ht hrest))
                  · rw [ite_eq_right hmain, ite_eq_right hmain]
                    simp only [decide_true, Bool.true_and]
                    by_cases hany : (decide (cfg.breakConfirm = .anyThreePens)) = true
                    · rw [ite_eq_left hany, ite_eq_left hany]
                      rw [← hs.2.2, ← ht.2.2, advances_emb, advances_emb]
                    · rw [ite_eq_right hany, ite_eq_right hany]
                      exact observeBreak_orderRel f d .noGap
                        f₁.start.pivot.extreme f₁.stop.pivot.extreme (b₁.length + 1)
                        (.cons hfe .nil) .nil false false (.cons hs (.cons ht hrest))

private theorem getLast_orderRel {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) :
    R (l₁.getLast h1) (l₂.getLast h2) := by
  have hgl := getLast?_orderRel h
  rw [List.getLast?_eq_getLast_of_ne_nil h1, List.getLast?_eq_getLast_of_ne_nil h2] at hgl
  exact hgl

private theorem isChain_penLinks_iff_dir_link {ps : List (Pen A)} :
    ps.IsChain penLinks ↔ ps.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) := by
  constructor
  · intro h
    exact h.imp fun _ _ hlink => ⟨pen_dir_ne_of_link hlink, hlink⟩
  · intro h
    exact h.imp fun _ _ hxy => hxy.2

private def OptionRel {α β : Type*} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

private theorem segmentOfPens_orderRel (f : OrderEmb A B) (firstPen : Nat) (endedBy : Option SegTermKind)
    {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (ch₁ : ps₁.IsChain penLinks) (ch₂ : ps₂.IsChain penLinks)
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    OptionRel (SegOrderRel f) (segmentOfPens firstPen endedBy ps₁) (segmentOfPens firstPen endedBy ps₂) := by
  cases hps with
  | nil => trivial
  | cons ha h1 =>
    cases h1 with
    | nil => trivial
    | cons hb h2 =>
      cases h2 with
      | nil => trivial
      | cons hc hmore =>
        rename_i a₁ a₂ b₁ b₂ c₁ c₂ m₁ m₂
        simp only [segmentOfPens]
        have hov : overlapsList a₂.range [b₂.range, c₂.range] ↔ overlapsList a₁.range [b₁.range, c₁.range] := by
          rw [ha.range, hb.range, hc.range]
          simpa using overlapsList_emb f a₁.range [b₁.range, c₁.range]
        have hlen : m₁.length = m₂.length := hmore.length_eq
        have hch1 := isChain_penLinks_iff_dir_link.mp ch₁
        have hch2 := isChain_penLinks_iff_dir_link.mp ch₂
        have hlast := getLast_orderRel (.cons hc hmore) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        have hfwd : advances a₂.dir a₂.start.pivot.extreme ((c₂ :: m₂).getLast (by simp)).stop.pivot.extreme =
            advances a₁.dir a₁.start.pivot.extreme ((c₁ :: m₁).getLast (by simp)).stop.pivot.extreme := by
          rw [← ha.1, ← ha.2.1, ← hlast.2.2, advances_emb]
        have hcond : (overlapsList a₁.range [b₁.range, c₁.range] ∧ m₁.length % 2 = 0 ∧
              (a₁ :: b₁ :: c₁ :: m₁).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
              advances a₁.dir a₁.start.pivot.extreme ((c₁ :: m₁).getLast (by simp)).stop.pivot.extreme = true) ↔
            (overlapsList a₂.range [b₂.range, c₂.range] ∧ m₂.length % 2 = 0 ∧
              (a₂ :: b₂ :: c₂ :: m₂).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
              advances a₂.dir a₂.start.pivot.extreme ((c₂ :: m₂).getLast (by simp)).stop.pivot.extreme = true) := by
          simp only [hov, hlen, hch1, hch2, hfwd]
        by_cases hcnd : overlapsList a₁.range [b₁.range, c₁.range] ∧ m₁.length % 2 = 0 ∧
            (a₁ :: b₁ :: c₁ :: m₁).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
            advances a₁.dir a₁.start.pivot.extreme ((c₁ :: m₁).getLast (by simp)).stop.pivot.extreme = true
        · rw [dite_eq_left hcnd, dite_eq_left (hcond.mp hcnd)]
          exact ⟨rfl, rfl, ha.1, hlen, .cons ha (.cons hb (.cons hc hmore))⟩
        · rw [dite_eq_right hcnd, dite_eq_right (mt hcond.mpr hcnd)]
          trivial

private theorem SegOrderRel.entry {f : OrderEmb A B} {s₁ : Segment A} {s₂ : Segment B}
    (h : SegOrderRel f s₁ s₂) : f.apply s₁.toSeg.entry = s₂.toSeg.entry := by
  have ha := (List.forall₂_cons.mp h.2.2.2.2).1
  exact ha.2.1

private theorem SegOrderRel.exit {f : OrderEmb A B} {s₁ : Segment A} {s₂ : Segment B}
    (h : SegOrderRel f s₁ s₂) : f.apply s₁.toSeg.exit = s₂.toSeg.exit := by
  have hcm := (List.forall₂_cons.mp (List.forall₂_cons.mp h.2.2.2.2).2).2
  have hlast := getLast_orderRel hcm (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
  exact hlast.2.2

private theorem SegOrderRel.range {f : OrderEmb A B} {s₁ : Segment A} {s₂ : Segment B}
    (h : SegOrderRel f s₁ s₂) : s₂.toSeg.range = mapBarEmb f s₁.toSeg.range := by
  obtain ⟨ha, htail⟩ := List.forall₂_cons.mp h.2.2.2.2
  have hmap : ∀ {t₁ : List (Pen A)} {t₂ : List (Pen B)},
      List.Forall₂ (PenOrderRel f) t₁ t₂ →
      t₂.map Pen.range = (t₁.map Pen.range).map (mapBarEmb f) := by
    intro t₁ t₂ ht
    induction ht with
    | nil => rfl
    | cons hp _ ih => simp only [List.map_cons, hp.range, ih]
  simp only [Segment.toSeg, ha.range, hmap htail]
  exact hullInterval_emb f s₁.a.range ((s₁.b :: s₁.c :: s₁.more).map Pen.range)

private theorem SegOrderRel.standardize {f : OrderEmb A B} {s₁ : Segment A} {s₂ : Segment B}
    (h : SegOrderRel f s₁ s₂) :
    f.apply (standardizeSegment s₁).1 = (standardizeSegment s₂).1 ∧
    f.apply (standardizeSegment s₁).2 = (standardizeSegment s₂).2 := by
  have hr := h.range
  unfold standardizeSegment
  rw [← h.2.2.1, hr]
  cases s₁.a.dir <;> simp [mapBarEmb]

private theorem forall₂_take {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (n : Nat) : List.Forall₂ R (l₁.take n) (l₂.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons hab _ ih =>
    cases n with
    | zero => simp
    | succ n => exact .cons hab (ih n)

private theorem forall₂_drop {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (n : Nat) : List.Forall₂ R (l₁.drop n) (l₂.drop n) := by
  induction h generalizing n with
  | nil => simp
  | cons hab _ ih =>
    cases n with
    | zero => exact .cons hab ‹_›
    | succ n => exact ih n

private theorem splicePen?_some_of_even_chain {ps : List (Pen A)}
    (ch : ps.IsChain penLinks) {a b : Pen A} {j : Nat}
    (ha : ps[0]? = some a) (hb : ps[j]? = some b) (heven : j % 2 = 0) :
    ∃ g, splicePen? a b = some g ∧
      g.start = a.start ∧ g.stop.pivot = b.stop.pivot ∧
      (g :: ps.drop (j + 1)).IsChain penLinks := by
  obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
  have hwalk : ∀ m (l : List (Pen A)) (x y : Pen A),
      l.IsChain penLinks → l[0]? = some x → l[2 * m]? = some y →
      x.start.pivot.kind = y.start.pivot.kind ∧ x.start.pivot.first ≤ y.start.pivot.first := by
    intro m
    induction m with
    | zero =>
      intro l x y _ hx hy
      rw [hx] at hy; cases Option.some.inj hy; exact ⟨rfl, Nat.le_refl _⟩
    | succ m ih =>
      intro l x y hch hx hy
      cases l with
      | nil => simp at hx
      | cons p0 r1 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        cases r1 with
        | nil =>
          have := (List.getElem?_eq_some_iff.mp hy).1; simp at this
        | cons p1 r2 =>
          cases r2 with
          | nil =>
            have := (List.getElem?_eq_some_iff.mp hy).1; simp at this; omega
          | cons p2 r3 =>
            obtain ⟨h01, hch1⟩ := List.isChain_cons_cons.mp hch
            obtain ⟨h12, hch2⟩ := List.isChain_cons_cons.mp hch1
            have hy' : (p2 :: r3)[2 * m]? = some y := by
              have hm2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
              rw [hm2, List.getElem?_cons_succ, List.getElem?_cons_succ] at hy
              exact hy
            obtain ⟨hk_ih, hf_ih⟩ := ih (p2 :: r3) p2 y hch2 rfl hy'
            have hsep0 := p0.stop.separated
            simp only [p0.linked] at hsep0
            have hsep1 := p1.stop.separated
            simp only [p1.linked] at hsep1
            have hk0 := (hsep0 p0.start.pivot rfl).1
            have hf0 := (hsep0 p0.start.pivot rfl).2
            have hk1 := (hsep1 p1.start.pivot rfl).1
            have hf1 := (hsep1 p1.start.pivot rfl).2
            change p0.stop.pivot = p1.start.pivot at h01
            change p1.stop.pivot = p2.start.pivot at h12
            have hk02 : p0.start.pivot.kind = p2.start.pivot.kind := by
              rw [h01] at hk0; rw [h12] at hk1
              cases hka : p0.start.pivot.kind <;> cases hkb : p1.start.pivot.kind <;>
                cases hkc : p2.start.pivot.kind <;> simp_all
            refine ⟨hk02.trans hk_ih, ?_⟩
            rw [h01] at hf0; rw [h12] at hf1
            omega
  obtain ⟨hkind_eq, hfirst_le⟩ := hwalk m ps a b ch ha hb
  have hsepb := b.stop.separated
  simp only [b.linked] at hsepb
  have hkb := (hsepb b.start.pivot rfl).1
  have hfb := (hsepb b.start.pivot rfl).2
  have hcond : a.start.pivot.kind ≠ b.stop.pivot.kind ∧ a.start.pivot.first + 3 ≤ b.stop.pivot.first :=
    ⟨by rw [hkind_eq]; exact hkb, by omega⟩
  refine ⟨⟨a.start, ⟨b.stop.pivot, some a.start.pivot, by simpa using hcond⟩, rfl⟩,
    by simp [splicePen?, hcond], rfl, rfl, ?_⟩
  have hdrop : ps.drop (2 * m) = b :: ps.drop (2 * m + 1) := by
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    have heq := (List.getElem?_eq_some_iff.mp hb).2
    simpa [heq] using List.drop_eq_getElem_cons hlt
  have hch_drop : (b :: ps.drop (2 * m + 1)).IsChain penLinks := hdrop ▸ ch.drop (2 * m)
  cases htl : ps.drop (2 * m + 1) with
  | nil => exact List.isChain_singleton _
  | cons q qs =>
    rw [htl] at hch_drop
    obtain ⟨hbq, hch_q⟩ := List.isChain_cons_cons.mp hch_drop
    exact List.isChain_cons_cons.mpr ⟨hbq, hch_q⟩

private theorem markFirstAbsorb_orderRel (f : OrderEmb A B) (d : Dir) (tip base L : A)
    (i last : Nat) {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    markFirstAbsorb d tip base L i last ps₁ =
      markFirstAbsorb d (f.apply tip) (f.apply base) (f.apply L) i last ps₂ := by
  induction hps generalizing L i last with
  | nil => rfl
  | cons hp hrest ih =>
    rename_i p₁ p₂ r₁ r₂
    simp only [markFirstAbsorb, hp.1, ← hp.2.1, ← hp.2.2, ne_eq, emb_eq_iff' f, advances_emb]
    split_ifs <;> first | rfl | exact ih _ _ _

private theorem atTimeMain_orderRel (f : OrderEmb A B)
    {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (ch₁ : ps₁.IsChain penLinks) (ch₂ : ps₂.IsChain penLinks)
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    match atTimeMain ps₁, atTimeMain ps₂ with
    | none, none => True
    | some (n₁, r₁, k₁, h₁, e₁), some (n₂, r₂, k₂, h₂, e₂) =>
      n₁ = n₂ ∧ r₁ = r₂ ∧ k₁ = k₂ ∧ PenOrderRel f h₁ h₂ ∧ e₁ = e₂ ∧
      (h₁ :: (ps₁.drop (n₁ + 1)).drop e₁).IsChain penLinks ∧
      (h₂ :: (ps₂.drop (n₂ + 1)).drop e₂).IsChain penLinks ∧
      List.Forall₂ (PenOrderRel f) (h₁ :: (ps₁.drop (n₁ + 1)).drop e₁) (h₂ :: (ps₂.drop (n₂ + 1)).drop e₂)
    | _, _ => False := by
  unfold atTimeMain
  cases hps with
  | nil => trivial
  | @cons a₁ a₂ rest₁ rest₂ ha hrest =>
    dsimp only
    have hlen : (a₁ :: rest₁).length = (a₂ :: rest₂).length := by simp [hrest.length_eq]
    rw [hlen]
    generalize ((List.range (((a₂ :: rest₂).length - 1) / 2)).map (fun n => 3 + 2 * n)) = ns
    induction ns with
    | nil => trivial
    | cons n ns ih =>
      simp only [List.findSome?_cons]
      have hps_all : List.Forall₂ (PenOrderRel f) (a₁ :: rest₁) (a₂ :: rest₂) := .cons ha hrest
      have htk := forall₂_take hps_all n
      have hdr := forall₂_drop hps_all n
      have hbrk : segmentBreak .main a₁.dir ((a₁ :: rest₁).take n) ((a₁ :: rest₁).drop n) =
          segmentBreak .main a₂.dir ((a₂ :: rest₂).take n) ((a₂ :: rest₂).drop n) := by
        rw [← ha.1]; exact segmentBreak_orderRel f .main a₁.dir htk hdr
      rw [hbrk]
      cases hbr : segmentBreak .main a₂.dir ((a₂ :: rest₂).take n) ((a₂ :: rest₂).drop n) with
      | none => exact ih
      | some r =>
        dsimp only
        have hseg := segmentOfPens_orderRel f 0 (some r) (ch₁.take n) (ch₂.take n) htk
        cases hs1 : segmentOfPens 0 (some r) ((a₁ :: rest₁).take n) with
        | none =>
          cases hs2 : segmentOfPens 0 (some r) ((a₂ :: rest₂).take n) with
          | none => exact ih
          | some _ => rw [hs1, hs2] at hseg; exact False.elim hseg
        | some s1 =>
          cases hs2 : segmentOfPens 0 (some r) ((a₂ :: rest₂).take n) with
          | none => rw [hs1, hs2] at hseg; exact False.elim hseg
          | some s2 =>
            cases hdr1 : (a₁ :: rest₁).drop n with
            | nil =>
              cases hdr2 : (a₂ :: rest₂).drop n with
              | nil => exact ih
              | cons _ _ => rw [hdr1, hdr2] at hdr; cases hdr
            | cons f₁ tl₁ =>
              cases hdr2 : (a₂ :: rest₂).drop n with
              | nil => rw [hdr1, hdr2] at hdr; cases hdr
              | cons f₂ tl₂ =>
                rw [hdr1, hdr2] at hdr
                obtain ⟨hf, htl⟩ := List.forall₂_cons.mp hdr
                have hdrop1_eq : (a₁ :: rest₁).drop (n + 1) = tl₁ := by
                  have := congrArg List.tail hdr1; simpa [List.tail_drop] using this
                have hdrop2_eq : (a₂ :: rest₂).drop (n + 1) = tl₂ := by
                  have := congrArg List.tail hdr2; simpa [List.tail_drop] using this
                have hch_f1 : (f₁ :: tl₁).IsChain penLinks := hdr1 ▸ ch₁.drop n
                have hch_f2 : (f₂ :: tl₂).IsChain penLinks := hdr2 ▸ ch₂.drop n
                dsimp only
                by_cases hr : r = .noGap
                · rw [ite_eq_left hr, ite_eq_left hr]
                  simp only [List.take_length]
                  have hmfa : markFirstAbsorb a₁.dir f₁.start.pivot.extreme f₁.stop.pivot.extreme f₁.stop.pivot.extreme 1 0 tl₁ =
                      markFirstAbsorb a₂.dir f₂.start.pivot.extreme f₂.stop.pivot.extreme f₂.stop.pivot.extreme 1 0 tl₂ := by
                    rw [← ha.1, ← hf.2.1, ← hf.2.2]
                    exact markFirstAbsorb_orderRel f a₁.dir _ _ _ 1 0 htl
                  rw [hmfa]
                  set j := markFirstAbsorb a₂.dir f₂.start.pivot.extreme f₂.stop.pivot.extreme f₂.stop.pivot.extreme 1 0 tl₂
                  by_cases hj0 : j = 0
                  · rw [ite_eq_left hj0, ite_eq_left hj0]
                    refine ⟨rfl, rfl, htl.length_eq, hf, rfl, ?_, ?_, ?_⟩
                    · rw [hdrop1_eq, List.drop_zero]; exact hch_f1
                    · rw [hdrop2_eq, List.drop_zero]; exact hch_f2
                    · rw [hdrop1_eq, hdrop2_eq, List.drop_zero, List.drop_zero]; exact .cons hf htl
                  · rw [ite_eq_right hj0, ite_eq_right hj0]
                    have hj_le : j ≤ tl₂.length := by
                      have hle := markFirstAbsorb_le a₂.dir f₂.start.pivot.extreme f₂.stop.pivot.extreme f₂.stop.pivot.extreme 1 0 tl₂ (by omega) (by omega)
                      omega
                    have hf2_opp : f₂.dir ≠ a₂.dir := by
                      unfold segmentBreak at hbr
                      rw [hdr2] at hbr
                      cases hl : (stdFeatureSeq a₂.dir (featureSeq a₂.dir ((a₂ :: rest₂).take n))).getLast? with
                      | none => rw [hl] at hbr; simp at hbr
                      | some l =>
                        rw [hl] at hbr
                        cases htl2_eq : tl₂ with
                        | nil => rw [htl2_eq] at hbr; simp at hbr
                        | cons s2 r2 =>
                          cases r2 with
                          | nil => rw [htl2_eq] at hbr; simp at hbr
                          | cons t2 r3 =>
                            rw [htl2_eq] at hbr; dsimp only at hbr
                            intro heq; simp [heq] at hbr
                    have hj_even : j % 2 = 0 :=
                      markFirstAbsorb_even a₂.dir _ _ _ f₂ 1 0 tl₂ hch_f2 (by decide)
                        (by simp [hf2_opp])
                    have hj_lt2 : j < (f₂ :: tl₂).length := by simp; omega
                    have hj_lt1 : j < (f₁ :: tl₁).length := by simp [htl.length_eq]; omega
                    obtain ⟨p₁, hp1⟩ : ∃ p₁, (f₁ :: tl₁)[j]? = some p₁ := ⟨(f₁ :: tl₁)[j]'hj_lt1, List.getElem?_eq_getElem hj_lt1⟩
                    obtain ⟨p₂, hp2⟩ : ∃ p₂, (f₂ :: tl₂)[j]? = some p₂ := ⟨(f₂ :: tl₂)[j]'hj_lt2, List.getElem?_eq_getElem hj_lt2⟩
                    obtain ⟨g₁, hg1, hg1_st, hg1_sp, hch_g1⟩ := splicePen?_some_of_even_chain hch_f1 rfl hp1 hj_even
                    obtain ⟨g₂, hg2, hg2_st, hg2_sp, hch_g2⟩ := splicePen?_some_of_even_chain hch_f2 rfl hp2 hj_even
                    rw [hp1, hp2]
                    dsimp only
                    rw [hg1, hg2]
                    have hp_rel : PenOrderRel f p₁ p₂ := by
                      have hfa : ∀ {l₁ : List (Pen A)} {l₂ : List (Pen B)} (h : List.Forall₂ (PenOrderRel f) l₁ l₂)
                          (idx : Nat) {a b}, l₁[idx]? = some a → l₂[idx]? = some b → PenOrderRel f a b := by
                        intro l₁ l₂ h
                        induction h with
                        | nil => intro idx a b h1; simp at h1
                        | cons ha _ ih =>
                          intro idx a b h1 h2
                          cases idx with
                          | zero => simp at h1 h2; subst h1 h2; exact ha
                          | succ k => exact ih k h1 h2
                      exact hfa (.cons hf htl) j hp1 hp2
                    have hg_rel : PenOrderRel f g₁ g₂ :=
                      ⟨by simp [Pen.dir, hg1_st, hg2_st]; exact hf.1,
                       by simp [hg1_st, hg2_st]; exact hf.2.1,
                       by simp [hg1_sp, hg2_sp]; exact hp_rel.2.2⟩
                    have hdrop_g1 : (f₁ :: tl₁).drop (j + 1) = tl₁.drop j := by simp
                    have hdrop_g2 : (f₂ :: tl₂).drop (j + 1) = tl₂.drop j := by simp
                    refine ⟨rfl, rfl, htl.length_eq, hg_rel, rfl, ?_, ?_, ?_⟩
                    · rw [hdrop1_eq, ← hdrop_g1]; exact hch_g1
                    · rw [hdrop2_eq, ← hdrop_g2]; exact hch_g2
                    · rw [hdrop1_eq, hdrop2_eq]; exact .cons hg_rel (forall₂_drop htl j)
                · rw [ite_eq_right hr, ite_eq_right hr]
                  refine ⟨rfl, rfl, htl.length_eq, hf, rfl, ?_, ?_, ?_⟩
                  · rw [hdrop1_eq, List.drop_zero]; exact hch_f1
                  · rw [hdrop2_eq, List.drop_zero]; exact hch_f2
                  · rw [hdrop1_eq, hdrop2_eq, List.drop_zero, List.drop_zero]; exact .cons hf htl

private theorem atTimeMain_some_stop_pivot {ps : List (Pen A)} {n k e : Nat} {r : SegTermKind} {h : Pen A}
    (hat : atTimeMain ps = some (n, r, k, h, e)) :
    ∃ (hbd : n + 1 + e ≤ ps.length), h.stop.pivot = (ps[n + e]'(by omega)).stop.pivot := by
  unfold atTimeMain at hat
  cases hps : ps with
  | nil => rw [hps] at hat; simp at hat
  | cons a rest =>
    rw [hps] at hat
    obtain ⟨m, _, hm_eq⟩ := List.exists_of_findSome?_eq_some hat
    dsimp only at hm_eq
    cases hbr : segmentBreak .main a.dir ((a :: rest).take m) ((a :: rest).drop m) with
    | none => rw [hbr] at hm_eq; simp at hm_eq
    | some rk =>
      rw [hbr] at hm_eq; dsimp only at hm_eq
      cases hsg : segmentOfPens 0 (some rk) ((a :: rest).take m) with
      | none => rw [hsg] at hm_eq; simp at hm_eq
      | some sg =>
        rw [hsg] at hm_eq
        cases hdr : (a :: rest).drop m with
        | nil => rw [hdr] at hm_eq; simp at hm_eq
        | cons f0 tl0 =>
          rw [hdr] at hm_eq
          have hlen_dr : (f0 :: tl0).length = (a :: rest).length - m := by rw [← hdr, List.length_drop]
          have hm_lt : m < (a :: rest).length := by
            have : 0 < (f0 :: tl0).length := by simp
            omega
          have hget_f0 : ∀ idx (hidx : idx < (f0 :: tl0).length),
              (f0 :: tl0)[idx] = (a :: rest)[m + idx]'(by
                simp only [List.length_cons] at hlen_dr hm_lt hidx ⊢; omega) := by
            intro idx hidx
            have h1' : ((a :: rest).drop m)[idx]? = some (f0 :: tl0)[idx] := by
              rw [hdr, List.getElem?_eq_getElem hidx]
            rw [List.getElem?_drop] at h1'
            exact (List.getElem?_eq_some_iff.mp h1').2.symm
          dsimp only at hm_eq
          by_cases hrk : rk = .noGap
          · rw [ite_eq_left hrk] at hm_eq
            simp only [List.take_length] at hm_eq
            set j0 := markFirstAbsorb a.dir f0.start.pivot.extreme f0.stop.pivot.extreme f0.stop.pivot.extreme 1 0 tl0
            have hj0_le : j0 ≤ tl0.length := by
              have hle := markFirstAbsorb_le a.dir f0.start.pivot.extreme f0.stop.pivot.extreme f0.stop.pivot.extreme 1 0 tl0 (by omega) (by omega)
              omega
            by_cases hjz : j0 = 0
            · rw [ite_eq_left hjz] at hm_eq
              simp only [Option.some.injEq, Prod.mk.injEq] at hm_eq
              rcases hm_eq with ⟨hmn, _, _, hmh, hme⟩
              subst hmn hmh hme
              refine ⟨by omega, ?_⟩
              have := hget_f0 0 (by simp)
              simpa using congrArg (fun p => p.stop.pivot) this
            · rw [ite_eq_right hjz] at hm_eq
              cases hp0 : (f0 :: tl0)[j0]? with
              | none => rw [hp0] at hm_eq; simp at hm_eq
              | some p0 =>
                rw [hp0] at hm_eq
                dsimp only at hm_eq
                cases hsp0 : splicePen? f0 p0 with
                | none => rw [hsp0] at hm_eq; simp at hm_eq
                | some g0 =>
                  rw [hsp0] at hm_eq
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm_eq
                  rcases hm_eq with ⟨hmn, _, _, hmh, hme⟩
                  subst hmn hmh hme
                  have hlt_j : j0 < (f0 :: tl0).length := (List.getElem?_eq_some_iff.mp hp0).1
                  have hp0_eq : (f0 :: tl0)[j0] = p0 := (List.getElem?_eq_some_iff.mp hp0).2
                  have hg0_sp : g0.stop.pivot = p0.stop.pivot := by
                    unfold splicePen? at hsp0
                    split_ifs at hsp0
                    simp only [Option.some.injEq] at hsp0
                    rw [← hsp0]
                  refine ⟨by simp only [List.length_cons] at hlen_dr ⊢; omega, ?_⟩
                  rw [hg0_sp, ← hp0_eq, hget_f0 j0 hlt_j]
          · rw [ite_eq_right hrk] at hm_eq
            simp only [Option.some.injEq, Prod.mk.injEq] at hm_eq
            rcases hm_eq with ⟨hmn, _, _, hmh, hme⟩
            subst hmn hmh hme
            refine ⟨by omega, ?_⟩
            have := hget_f0 0 (by simp)
            simpa using congrArg (fun p => p.stop.pivot) this

private theorem winnerMain_orderRel (f : OrderEmb A B)
    {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (ch₁ : ps₁.IsChain penLinks) (ch₂ : ps₂.IsChain penLinks)
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    match ps₁.inits.findSome? atTimeMain, ps₂.inits.findSome? atTimeMain with
    | none, none => True
    | some (n₁, r₁, k₁, h₁, e₁), some (n₂, r₂, k₂, h₂, e₂) =>
      n₁ = n₂ ∧ r₁ = r₂ ∧ k₁ = k₂ ∧ PenOrderRel f h₁ h₂ ∧ e₁ = e₂ ∧
      (h₁ :: (ps₁.drop (n₁ + 1)).drop e₁).IsChain penLinks ∧
      (h₂ :: (ps₂.drop (n₂ + 1)).drop e₂).IsChain penLinks ∧
      List.Forall₂ (PenOrderRel f) (h₁ :: (ps₁.drop (n₁ + 1)).drop e₁) (h₂ :: (ps₂.drop (n₂ + 1)).drop e₂)
    | _, _ => False := by
  have hlen : ps₁.length = ps₂.length := hps.length_eq
  have hinits1 : ps₁.inits = (List.range (ps₁.length + 1)).map ps₁.take := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [List.getElem_inits]
  have hinits2 : ps₂.inits = (List.range (ps₂.length + 1)).map ps₂.take := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [List.getElem_inits]
  rw [hinits1, hinits2, hlen]
  suffices hgo : ∀ (ts : List Nat), (∀ t ∈ ts, t ≤ ps₂.length) →
      match (ts.map ps₁.take).findSome? atTimeMain, (ts.map ps₂.take).findSome? atTimeMain with
      | none, none => True
      | some (n₁, r₁, k₁, h₁, e₁), some (n₂, r₂, k₂, h₂, e₂) =>
        n₁ = n₂ ∧ r₁ = r₂ ∧ k₁ = k₂ ∧ PenOrderRel f h₁ h₂ ∧ e₁ = e₂ ∧
        (h₁ :: (ps₁.drop (n₁ + 1)).drop e₁).IsChain penLinks ∧
        (h₂ :: (ps₂.drop (n₂ + 1)).drop e₂).IsChain penLinks ∧
        List.Forall₂ (PenOrderRel f) (h₁ :: (ps₁.drop (n₁ + 1)).drop e₁) (h₂ :: (ps₂.drop (n₂ + 1)).drop e₂)
      | _, _ => False by
    exact hgo (List.range (ps₂.length + 1)) (fun t ht => Nat.lt_succ_iff.mp (List.mem_range.mp ht))
  intro ts hts
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    simp only [List.map_cons, List.findSome?_cons]
    have ht_le : t ≤ ps₂.length := hts t (by simp)
    have hat := atTimeMain_orderRel f (ch₁.take t) (ch₂.take t) (forall₂_take hps t)
    cases h1 : atTimeMain (ps₁.take t) with
    | none =>
      cases h2 : atTimeMain (ps₂.take t) with
      | none => exact ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
      | some _ => rw [h1, h2] at hat; exact False.elim hat
    | some tup1 =>
      cases h2 : atTimeMain (ps₂.take t) with
      | none => rw [h1, h2] at hat; exact False.elim hat
      | some tup2 =>
        rw [h1, h2] at hat
        rcases tup1 with ⟨n, r, k, h₁, e⟩
        rcases tup2 with ⟨n', r', k', h₂, e'⟩
        rcases hat with ⟨rfl, rfl, rfl, hh_rel, rfl, _, _, _⟩
        obtain ⟨hbd1, hstop1'⟩ := atTimeMain_some_stop_pivot h1
        obtain ⟨hbd2, hstop2'⟩ := atTimeMain_some_stop_pivot h2
        have hbd1' : n + 1 + e ≤ t := by simp only [List.length_take] at hbd1; omega
        have hstop1 : h₁.stop.pivot = (ps₁[n + e]'(by omega)).stop.pivot := by
          simpa [List.getElem_take] using hstop1'
        have hstop2 : h₂.stop.pivot = (ps₂[n + e]'(by omega)).stop.pivot := by
          simpa [List.getElem_take] using hstop2'
        have hch_full1 : (h₁ :: (ps₁.drop (n + 1)).drop e).IsChain penLinks := by
          rw [List.drop_drop]
          have hdr := List.drop_eq_getElem_cons (show n + e < ps₁.length by omega)
          have hch_d : (ps₁[n + e]'(by omega) :: ps₁.drop (n + e + 1)).IsChain penLinks := hdr ▸ ch₁.drop (n + e)
          have hadd : n + 1 + e = n + e + 1 := by omega
          rw [hadd]
          cases htl : ps₁.drop (n + e + 1) with
          | nil => exact List.isChain_singleton _
          | cons q qs =>
            rw [htl] at hch_d
            obtain ⟨hl, hcr⟩ := List.isChain_cons_cons.mp hch_d
            exact List.isChain_cons_cons.mpr ⟨by change h₁.stop.pivot = q.start.pivot; rw [hstop1]; exact hl, hcr⟩
        have hch_full2 : (h₂ :: (ps₂.drop (n + 1)).drop e).IsChain penLinks := by
          rw [List.drop_drop]
          have hdr := List.drop_eq_getElem_cons (show n + e < ps₂.length by omega)
          have hch_d : (ps₂[n + e]'(by omega) :: ps₂.drop (n + e + 1)).IsChain penLinks := hdr ▸ ch₂.drop (n + e)
          have hadd : n + 1 + e = n + e + 1 := by omega
          rw [hadd]
          cases htl : ps₂.drop (n + e + 1) with
          | nil => exact List.isChain_singleton _
          | cons q qs =>
            rw [htl] at hch_d
            obtain ⟨hl, hcr⟩ := List.isChain_cons_cons.mp hch_d
            exact List.isChain_cons_cons.mpr ⟨by change h₂.stop.pivot = q.start.pivot; rw [hstop2]; exact hl, hcr⟩
        exact ⟨rfl, rfl, rfl, hh_rel, rfl, hch_full1, hch_full2,
          .cons hh_rel (forall₂_drop (forall₂_drop hps (n + 1)) e)⟩

private theorem editConfirmOnce_orderRel (f : OrderEmb A B) (j : Nat)
    {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (ch₁ : ps₁.IsChain penLinks) (ch₂ : ps₂.IsChain penLinks)
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    let r₁ := editConfirmOnce j ps₁
    let r₂ := editConfirmOnce j ps₂
    r₁.2 = r₂.2 ∧ r₁.1.IsChain penLinks ∧ r₂.1.IsChain penLinks ∧
    List.Forall₂ (PenOrderRel f) r₁.1 r₂.1 := by
  induction j generalizing ps₁ ps₂ with
  | zero =>
    cases hps with
    | nil => exact ⟨rfl, .nil, .nil, .nil⟩
    | @cons a₁ a₂ _ _ ha h1 =>
      cases h1 with
      | nil => exact ⟨rfl, ch₁, ch₂, .cons ha .nil⟩
      | @cons x₁ x₂ _ _ hx h2 =>
        cases h2 with
        | nil => exact ⟨rfl, ch₁, ch₂, .cons ha (.cons hx .nil)⟩
        | @cons b₁ b₂ r₁ r₂ hb hrest =>
          simp only [editConfirmOnce]
          have hinc : a₂.range.contains b₂.range ↔ a₁.range.contains b₁.range := by
            rw [ha.range, hb.range]
            exact Chan.Proofs.SymmetryBasics.mapBarEmb_contains f a₁.range b₁.range
          by_cases hc : a₁.range.contains b₁.range
          · rw [ite_eq_left hc, ite_eq_left (hinc.mpr hc)]
            obtain ⟨g₁, hg1, hg1_st, hg1_sp, hch_g1⟩ :=
              splicePen?_some_of_even_chain ch₁ (j := 2) rfl rfl (by decide)
            obtain ⟨g₂, hg2, hg2_st, hg2_sp, hch_g2⟩ :=
              splicePen?_some_of_even_chain ch₂ (j := 2) rfl rfl (by decide)
            rw [hg1, hg2]
            have hg_rel : PenOrderRel f g₁ g₂ :=
              ⟨by simp [Pen.dir, hg1_st, hg2_st]; exact ha.1,
               by simp [hg1_st, hg2_st]; exact ha.2.1,
               by simp [hg1_sp, hg2_sp]; exact hb.2.2⟩
            exact ⟨rfl, hch_g1, hch_g2, .cons hg_rel hrest⟩
          · rw [ite_eq_right hc, ite_eq_right (mt hinc.mp hc)]
            exact ⟨rfl, ch₁, ch₂, .cons ha (.cons hx (.cons hb hrest))⟩
  | succ j ih =>
    cases hps with
    | nil => exact ⟨rfl, .nil, .nil, .nil⟩
    | cons ha hrest =>
      rename_i a₁ a₂ t₁ t₂
      have ch₁_t : t₁.IsChain penLinks := by
        cases t₁ with
        | nil => exact .nil
        | cons _ _ => exact (List.isChain_cons_cons.mp ch₁).2
      have ch₂_t : t₂.IsChain penLinks := by
        cases t₂ with
        | nil => exact .nil
        | cons _ _ => exact (List.isChain_cons_cons.mp ch₂).2
      obtain ⟨h2, hch1', hch2', hrel'⟩ := ih ch₁_t ch₂_t hrest
      simp only [editConfirmOnce]
      have hhead_start : ∀ (k : Nat) (l : List (Pen A)) (p q : Pen A),
          l.head? = some p → (editConfirmOnce k l).1.head? = some q → q.start = p.start := by
        intro k l p q hp hq
        cases k with
        | zero =>
          cases l with
          | nil => simp at hp
          | cons u us =>
            simp only [List.head?_cons, Option.some.injEq] at hp; subst hp
            cases us with
            | nil => simp [editConfirmOnce] at hq; rw [← hq]
            | cons x xs =>
              cases xs with
              | nil => simp [editConfirmOnce] at hq; rw [← hq]
              | cons b bs =>
                simp only [editConfirmOnce] at hq
                split_ifs at hq
                · cases hsp : splicePen? u b with
                  | none => rw [hsp] at hq; simp at hq; rw [← hq]
                  | some g =>
                    rw [hsp] at hq; simp at hq; rw [← hq]
                    unfold splicePen? at hsp; split_ifs at hsp
                    simp only [Option.some.injEq] at hsp; rw [← hsp]
                · simp at hq; rw [← hq]
        | succ k =>
          cases l with
          | nil => simp at hp
          | cons u us =>
            simp only [List.head?_cons, Option.some.injEq] at hp; subst hp
            simp only [editConfirmOnce, List.head?_cons, Option.some.injEq] at hq
            rw [← hq]
      have hhead_start2 : ∀ (k : Nat) (l : List (Pen B)) (p q : Pen B),
          l.head? = some p → (editConfirmOnce k l).1.head? = some q → q.start = p.start := by
        intro k l p q hp hq
        cases k with
        | zero =>
          cases l with
          | nil => simp at hp
          | cons u us =>
            simp only [List.head?_cons, Option.some.injEq] at hp; subst hp
            cases us with
            | nil => simp [editConfirmOnce] at hq; rw [← hq]
            | cons x xs =>
              cases xs with
              | nil => simp [editConfirmOnce] at hq; rw [← hq]
              | cons b bs =>
                simp only [editConfirmOnce] at hq
                split_ifs at hq
                · cases hsp : splicePen? u b with
                  | none => rw [hsp] at hq; simp at hq; rw [← hq]
                  | some g =>
                    rw [hsp] at hq; simp at hq; rw [← hq]
                    unfold splicePen? at hsp; split_ifs at hsp
                    simp only [Option.some.injEq] at hsp; rw [← hsp]
                · simp at hq; rw [← hq]
        | succ k =>
          cases l with
          | nil => simp at hp
          | cons u us =>
            simp only [List.head?_cons, Option.some.injEq] at hp; subst hp
            simp only [editConfirmOnce, List.head?_cons, Option.some.injEq] at hq
            rw [← hq]
      refine ⟨h2, ?_, ?_, .cons ha hrel'⟩
      · cases he1 : (editConfirmOnce j t₁).1 with
        | nil => exact List.isChain_singleton _
        | cons q qs =>
          rw [he1] at hch1'
          cases t₁ with
          | nil => simp [editConfirmOnce] at he1
          | cons p ps =>
            have hq_st := hhead_start j (p :: ps) p q rfl (by simp [he1])
            obtain ⟨hap, _⟩ := List.isChain_cons_cons.mp ch₁
            exact List.isChain_cons_cons.mpr ⟨by change a₁.stop.pivot = q.start.pivot; rw [hq_st]; exact hap, hch1'⟩
      · cases he2 : (editConfirmOnce j t₂).1 with
        | nil => exact List.isChain_singleton _
        | cons q qs =>
          rw [he2] at hch2'
          cases t₂ with
          | nil => simp [editConfirmOnce] at he2
          | cons p ps =>
            have hq_st := hhead_start2 j (p :: ps) p q rfl (by simp [he2])
            obtain ⟨hap, _⟩ := List.isChain_cons_cons.mp ch₂
            exact List.isChain_cons_cons.mpr ⟨by change a₂.stop.pivot = q.start.pivot; rw [hq_st]; exact hap, hch2'⟩

private theorem walkMain_orderRel (f : OrderEmb A B)
    {orig₁ : List (Pen A)} {orig₂ : List (Pen B)}
    (cho₁ : orig₁.IsChain penLinks) (cho₂ : orig₂.IsChain penLinks)
    (horig : List.Forall₂ (PenOrderRel f) orig₁ orig₂) :
    ∀ (fuel : Nat) (pos : Nat → Nat) {rest₁ : List (Pen A)} {rest₂ : List (Pen B)},
      rest₁.IsChain penLinks → rest₂.IsChain penLinks →
      List.Forall₂ (PenOrderRel f) rest₁ rest₂ →
      List.Forall₂ (SegOrderRel f)
        (segmentTrace.walkMain orig₁ pos rest₁ fuel)
        (segmentTrace.walkMain orig₂ pos rest₂ fuel)
  | 0, _, _, _, _, _, _ => .nil
  | fuel + 1, pos, rest₁, rest₂, ch₁, ch₂, hrest => by
    unfold segmentTrace.walkMain
    have hw := winnerMain_orderRel f ch₁ ch₂ hrest
    cases hw1 : rest₁.inits.findSome? atTimeMain <;>
    cases hw2 : rest₂.inits.findSome? atTimeMain <;>
    rw [hw1, hw2] at hw
    · dsimp only
      have hlen : rest₁.length = rest₂.length := hrest.length_eq
      have hfind : (List.map (fun n => 3 + 2 * n) (List.range ((rest₁.length - 1) / 2))).reverse.findSome?
            (fun n => match segmentOfPens 0 none (rest₁.take n) with | some _ => some n | none => none) =
          (List.map (fun n => 3 + 2 * n) (List.range ((rest₂.length - 1) / 2))).reverse.findSome?
            (fun n => match segmentOfPens 0 none (rest₂.take n) with | some _ => some n | none => none) := by
        rw [hlen]
        congr 1; funext n
        have hs := segmentOfPens_orderRel f 0 none (ch₁.take n) (ch₂.take n) (forall₂_take hrest n)
        cases h1 : segmentOfPens 0 none (rest₁.take n) with
        | none =>
          cases h2 : segmentOfPens 0 none (rest₂.take n) with
          | none => rfl
          | some _ => rw [h1, h2] at hs; exact False.elim hs
        | some _ =>
          cases h2 : segmentOfPens 0 none (rest₂.take n) with
          | none => rw [h1, h2] at hs; exact False.elim hs
          | some _ => rfl
      generalize hf1 : (List.map (fun n => 3 + 2 * n) (List.range ((rest₁.length - 1) / 2))).reverse.findSome?
          (fun n => match segmentOfPens 0 none (rest₁.take n) with | some _ => some n | none => none) = o1 at hfind ⊢
      generalize hf2 : (List.map (fun n => 3 + 2 * n) (List.range ((rest₂.length - 1) / 2))).reverse.findSome?
          (fun n => match segmentOfPens 0 none (rest₂.take n) with | some _ => some n | none => none) = o2 at hfind ⊢
      subst hfind
      cases o1 with
      | none => exact .nil
      | some n =>
        dsimp only
        have hs := segmentOfPens_orderRel f (pos 0) none
          ((cho₁.drop (pos 0)).take (pos n - pos 0))
          ((cho₂.drop (pos 0)).take (pos n - pos 0))
          (forall₂_take (forall₂_drop horig (pos 0)) (pos n - pos 0))
        cases h1 : segmentOfPens (pos 0) none ((orig₁.drop (pos 0)).take (pos n - pos 0)) <;>
        cases h2 : segmentOfPens (pos 0) none ((orig₂.drop (pos 0)).take (pos n - pos 0)) <;>
        rw [h1, h2] at hs
        · exact .nil
        · exact False.elim hs
        · exact False.elim hs
        · exact .cons hs .nil
    · exact False.elim hw
    · exact False.elim hw
    · rename_i tup1 tup2
      rcases tup1 with ⟨n₁, r₁, k₁, h₁, e₁⟩
      rcases tup2 with ⟨n₂, r₂, k₂, h₂, e₂⟩
      rcases hw with ⟨rfl, rfl, rfl, _, rfl, hch1_t, hch2_t, hrel_t⟩
      dsimp only
      have hres :
          (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁)
           else (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁, 0)).2 =
          (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁)
           else (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁, 0)).2 ∧
          (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁)
           else (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁, 0)).1.IsChain penLinks ∧
          (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁)
           else (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁, 0)).1.IsChain penLinks ∧
          List.Forall₂ (PenOrderRel f)
            (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁)
             else (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁, 0)).1
            (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁)
             else (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁, 0)).1 := by
        by_cases hr : r₁ = .noGap
        · rw [ite_eq_left hr, ite_eq_left hr]
          exact editConfirmOnce_orderRel f (k₁ - e₁) hch1_t hch2_t hrel_t
        · rw [ite_eq_right hr, ite_eq_right hr]
          exact ⟨rfl, hch1_t, hch2_t, hrel_t⟩
      rcases hres with ⟨hh_eq, hch1_q, hch2_q, hrel_q⟩
      rw [hh_eq]
      have hih := walkMain_orderRel f cho₁ cho₂ horig fuel
        (fun v => pos (n₁ + v + (if 0 < v then e₁ else 0) +
          (if k₁ - e₁ < v then
            (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁)
             else (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁, 0)).2
          else 0)))
        hch1_q hch2_q hrel_q
      have hs := segmentOfPens_orderRel f (pos 0) (some r₁)
        ((cho₁.drop (pos 0)).take (pos n₁ - pos 0))
        ((cho₂.drop (pos 0)).take (pos n₁ - pos 0))
        (forall₂_take (forall₂_drop horig (pos 0)) (pos n₁ - pos 0))
      cases h1 : segmentOfPens (pos 0) (some r₁) ((orig₁.drop (pos 0)).take (pos n₁ - pos 0)) <;>
      cases h2 : segmentOfPens (pos 0) (some r₁) ((orig₂.drop (pos 0)).take (pos n₁ - pos 0)) <;>
      rw [h1, h2] at hs
      · exact hih
      · exact False.elim hs
      · exact False.elim hs
      · exact .cons hs hih

private theorem isExtremeVertex_orderRel (f : OrderEmb A B) (d : Dir)
    {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    isExtremeVertex d ps₁ = isExtremeVertex d ps₂ := by
  unfold isExtremeVertex
  have hrev := List.forall₂_reverse_iff.mpr hps
  generalize hr1 : ps₁.reverse = l₁ at hrev ⊢
  generalize hr2 : ps₂.reverse = l₂ at hrev ⊢
  cases hrev with
  | nil => rfl
  | @cons p₁ p₂ pr₁ pr₂ hp hprior =>
    dsimp only
    clear hr1 hr2
    induction hprior with
    | nil => rfl
    | @cons q₁ q₂ _ _ hq hrest ih =>
      simp only [List.all_cons, hq.1, ← hq.2.2, ← hp.2.2, advances_emb, ih]

private theorem orElse_orderRel {α β : Type*} {R : α → β → Prop}
    {o₁ : Option α} {p₁ : Unit → Option α} {o₂ : Option β} {p₂ : Unit → Option β}
    (ho : OptionRel R o₁ o₂) (hp : OptionRel R (p₁ ()) (p₂ ())) :
    OptionRel R (o₁.orElse p₁) (o₂.orElse p₂) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simpa [Option.orElse] using hp
    | some _ => exact False.elim ho
  | some _ =>
    cases o₂ with
    | none => exact False.elim ho
    | some _ => simpa [Option.orElse] using ho

private theorem nextSegment_orderRel (f : OrderEmb A B) (cfg : SegRuleConfig) (start : Nat)
    {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (ch₁ : ps₁.IsChain penLinks) (ch₂ : ps₂.IsChain penLinks)
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    OptionRel (SegOrderRel f) (nextSegment cfg start ps₁) (nextSegment cfg start ps₂) := by
  unfold nextSegment
  cases hps with
  | nil => trivial
  | cons ha hrest =>
    rename_i a₁ a₂ r₁ r₂
    have hps_all : List.Forall₂ (PenOrderRel f) (a₁ :: r₁) (a₂ :: r₂) := .cons ha hrest
    dsimp only
    have hlen : (a₁ :: r₁).length = (a₂ :: r₂).length := hps_all.length_eq
    apply orElse_orderRel (R := SegOrderRel f)
    · by_cases hmain : cfg = .main
      · rw [ite_eq_left hmain, ite_eq_left hmain]
        have hw := winnerMain_orderRel f ch₁ ch₂ hps_all
        cases hw1 : (a₁ :: r₁).inits.findSome? atTimeMain with
        | none =>
          cases hw2 : (a₂ :: r₂).inits.findSome? atTimeMain with
          | none => trivial
          | some _ => rw [hw1, hw2] at hw; exact False.elim hw
        | some t1 =>
          cases hw2 : (a₂ :: r₂).inits.findSome? atTimeMain with
          | none => rw [hw1, hw2] at hw; exact False.elim hw
          | some t2 =>
            rw [hw1, hw2] at hw
            rcases t1 with ⟨n₁, r₁', _, _, _⟩
            rcases t2 with ⟨n₂, r₂', _, _, _⟩
            rcases hw with ⟨rfl, rfl, _⟩
            exact segmentOfPens_orderRel f start (some r₁') (ch₁.take n₁) (ch₂.take n₁) (forall₂_take hps_all n₁)
      · rw [ite_eq_right hmain, ite_eq_right hmain, hlen]
        generalize ((List.range (((a₂ :: r₂).length - 1) / 2)).map (fun n => 3 + 2 * n)) = ns
        induction ns with
        | nil => trivial
        | cons n ns ih =>
          simp only [List.findSome?_cons]
          have htk := forall₂_take hps_all n
          have hex : isExtremeVertex a₁.dir ((a₁ :: r₁).take n) = isExtremeVertex a₂.dir ((a₂ :: r₂).take n) := by
            rw [← ha.1]; exact isExtremeVertex_orderRel f a₁.dir htk
          rw [hex]
          by_cases hpiv : (cfg.pivot = .extremeVertex && !isExtremeVertex a₂.dir ((a₂ :: r₂).take n)) = true
          · rw [ite_eq_left hpiv, ite_eq_left hpiv]; exact ih
          · rw [ite_eq_right hpiv, ite_eq_right hpiv]
            have hbrk : segmentBreak cfg a₁.dir ((a₁ :: r₁).take n) ((a₁ :: r₁).drop n) =
                segmentBreak cfg a₂.dir ((a₂ :: r₂).take n) ((a₂ :: r₂).drop n) := by
              rw [← ha.1]; exact segmentBreak_orderRel f cfg a₁.dir htk (forall₂_drop hps_all n)
            rw [hbrk]
            cases hbr : segmentBreak cfg a₂.dir ((a₂ :: r₂).take n) ((a₂ :: r₂).drop n) with
            | none => exact ih
            | some reason =>
              dsimp only
              have hs := segmentOfPens_orderRel f start (some reason) (ch₁.take n) (ch₂.take n) htk
              cases hs1 : segmentOfPens start (some reason) ((a₁ :: r₁).take n) with
              | none =>
                cases hs2 : segmentOfPens start (some reason) ((a₂ :: r₂).take n) with
                | none => exact ih
                | some _ => rw [hs1, hs2] at hs; exact False.elim hs
              | some s1 =>
                cases hs2 : segmentOfPens start (some reason) ((a₂ :: r₂).take n) with
                | none => rw [hs1, hs2] at hs; exact False.elim hs
                | some s2 => rw [hs1, hs2] at hs; exact hs
    · rw [hlen]
      generalize ((List.range (((a₂ :: r₂).length - 1) / 2)).map (fun n => 3 + 2 * n)).reverse = ns
      induction ns with
      | nil => trivial
      | cons n ns ih =>
        simp only [List.findSome?_cons]
        have hs := segmentOfPens_orderRel f start none (ch₁.take n) (ch₂.take n) (forall₂_take hps_all n)
        cases hs1 : segmentOfPens start none ((a₁ :: r₁).take n) with
        | none =>
          cases hs2 : segmentOfPens start none ((a₂ :: r₂).take n) with
          | none => exact ih
          | some _ => rw [hs1, hs2] at hs; exact False.elim hs
        | some s1 =>
          cases hs2 : segmentOfPens start none ((a₂ :: r₂).take n) with
          | none => rw [hs1, hs2] at hs; exact False.elim hs
          | some s2 => rw [hs1, hs2] at hs; exact hs

private theorem walk_orderRel (f : OrderEmb A B) (cfg : SegRuleConfig) :
    ∀ (fuel start : Nat) {ps₁ : List (Pen A)} {ps₂ : List (Pen B)},
      ps₁.IsChain penLinks → ps₂.IsChain penLinks →
      List.Forall₂ (PenOrderRel f) ps₁ ps₂ →
      List.Forall₂ (SegOrderRel f)
        (segmentTrace.walk cfg start ps₁ fuel)
        (segmentTrace.walk cfg start ps₂ fuel)
  | 0, _, _, _, _, _, _ => .nil
  | fuel + 1, start, ps₁, ps₂, ch₁, ch₂, hps => by
    unfold segmentTrace.walk
    have hns := nextSegment_orderRel f cfg start ch₁ ch₂ hps
    cases h1 : nextSegment cfg start ps₁ with
    | none =>
      cases h2 : nextSegment cfg start ps₂ with
      | none => exact .nil
      | some _ => rw [h1, h2] at hns; exact False.elim hns
    | some s₁ =>
      cases h2 : nextSegment cfg start ps₂ with
      | none => rw [h1, h2] at hns; exact False.elim hns
      | some s₂ =>
        rw [h1, h2] at hns
        dsimp only
        rw [← hns.2.1, ← hns.2.2.2.1]
        by_cases he : s₁.endedBy.isSome = true
        · rw [ite_eq_left he, ite_eq_left he]
          exact .cons hns (walk_orderRel f cfg fuel (start + (3 + s₁.more.length))
            (ch₁.drop _) (ch₂.drop _) (forall₂_drop hps _))
        · rw [ite_eq_right he, ite_eq_right he]
          exact .cons hns .nil

private theorem segmentTrace_orderRel (f : OrderEmb A B) (cfg : SegRuleConfig) (start : Nat)
    {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (ch₁ : ps₁.IsChain penLinks) (ch₂ : ps₂.IsChain penLinks)
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    List.Forall₂ (SegOrderRel f) (segmentTrace cfg ps₁ start) (segmentTrace cfg ps₂ start) := by
  unfold segmentTrace
  dsimp only
  have hdr := forall₂_drop hps start
  have hlen : (ps₁.drop start).length = (ps₂.drop start).length := hdr.length_eq
  rw [hlen]
  by_cases hmain : cfg = .main
  · rw [ite_eq_left hmain, ite_eq_left hmain]
    exact walkMain_orderRel f ch₁ ch₂ hps _ (start + ·) (ch₁.drop start) (ch₂.drop start) hdr
  · rw [ite_eq_right hmain, ite_eq_right hmain]
    exact walk_orderRel f cfg _ start (ch₁.drop start) (ch₂.drop start) hdr

private theorem fm33ConfirmedWithClock_go_orderRel (f : OrderEmb A B)
    {orig₁ : List (Pen A)} {orig₂ : List (Pen B)}
    (cho₁ : orig₁.IsChain penLinks) (cho₂ : orig₂.IsChain penLinks)
    (horig : List.Forall₂ (PenOrderRel f) orig₁ orig₂) :
    ∀ (fuel : Nat) (pos : Nat → Nat) {rest₁ : List (Pen A)} {rest₂ : List (Pen B)} (prevCum : Nat),
      rest₁.IsChain penLinks → rest₂.IsChain penLinks →
      List.Forall₂ (PenOrderRel f) rest₁ rest₂ →
      List.Forall₂ (fun x y => SegOrderRel f x.1 y.1 ∧ x.2 = y.2)
        (fm33ConfirmedWithClock.go orig₁ pos rest₁ fuel prevCum)
        (fm33ConfirmedWithClock.go orig₂ pos rest₂ fuel prevCum)
  | 0, _, _, _, _, _, _, _ => .nil
  | fuel + 1, pos, rest₁, rest₂, prevCum, ch₁, ch₂, hrest => by
    unfold fm33ConfirmedWithClock.go
    have hw := winnerMain_orderRel f ch₁ ch₂ hrest
    cases hw1 : rest₁.inits.findSome? atTimeMain <;>
    cases hw2 : rest₂.inits.findSome? atTimeMain <;>
    rw [hw1, hw2] at hw
    · exact .nil
    · exact False.elim hw
    · exact False.elim hw
    · rename_i tup1 tup2
      rcases tup1 with ⟨n₁, r₁, k₁, h₁, e₁⟩
      rcases tup2 with ⟨n₂, r₂, k₂, h₂, e₂⟩
      rcases hw with ⟨rfl, rfl, rfl, _, rfl, hch1_t, hch2_t, hrel_t⟩
      dsimp only
      have hres :
          (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁)
           else (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁, 0)).2 =
          (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁)
           else (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁, 0)).2 ∧
          (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁)
           else (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁, 0)).1.IsChain penLinks ∧
          (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁)
           else (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁, 0)).1.IsChain penLinks ∧
          List.Forall₂ (PenOrderRel f)
            (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁)
             else (h₁ :: (rest₁.drop (n₁ + 1)).drop e₁, 0)).1
            (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁)
             else (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁, 0)).1 := by
        by_cases hr : r₁ = .noGap
        · rw [ite_eq_left hr, ite_eq_left hr]
          exact editConfirmOnce_orderRel f (k₁ - e₁) hch1_t hch2_t hrel_t
        · rw [ite_eq_right hr, ite_eq_right hr]
          exact ⟨rfl, hch1_t, hch2_t, hrel_t⟩
      rcases hres with ⟨hh_eq, hch1_q, hch2_q, hrel_q⟩
      rw [hh_eq]
      have hih := fm33ConfirmedWithClock_go_orderRel f cho₁ cho₂ horig fuel
        (fun v => pos (n₁ + v + (if 0 < v then e₁ else 0) +
          (if k₁ - e₁ < v then
            (if r₁ = .noGap then editConfirmOnce (k₁ - e₁) (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁)
             else (h₂ :: (rest₂.drop (n₁ + 1)).drop e₁, 0)).2
          else 0)))
        (max prevCum (pos (n₁ + k₁))) hch1_q hch2_q hrel_q
      have hs := segmentOfPens_orderRel f (pos 0) (some r₁)
        ((cho₁.drop (pos 0)).take (pos n₁ - pos 0))
        ((cho₂.drop (pos 0)).take (pos n₁ - pos 0))
        (forall₂_take (forall₂_drop horig (pos 0)) (pos n₁ - pos 0))
      cases h1 : segmentOfPens (pos 0) (some r₁) ((orig₁.drop (pos 0)).take (pos n₁ - pos 0)) <;>
      cases h2 : segmentOfPens (pos 0) (some r₁) ((orig₂.drop (pos 0)).take (pos n₁ - pos 0)) <;>
      rw [h1, h2] at hs
      · exact hih
      · exact False.elim hs
      · exact False.elim hs
      · exact .cons ⟨hs, rfl⟩ hih

private theorem fm33ConfirmedWithClock_orderRel (f : OrderEmb A B) (start : Nat)
    {ps₁ : List (Pen A)} {ps₂ : List (Pen B)}
    (ch₁ : ps₁.IsChain penLinks) (ch₂ : ps₂.IsChain penLinks)
    (hps : List.Forall₂ (PenOrderRel f) ps₁ ps₂) :
    List.Forall₂ (fun x y => SegOrderRel f x.1 y.1 ∧ x.2 = y.2)
      (fm33ConfirmedWithClock ps₁ start) (fm33ConfirmedWithClock ps₂ start) := by
  unfold fm33ConfirmedWithClock
  dsimp only
  have hdr := forall₂_drop hps start
  rw [hdr.length_eq]
  exact fm33ConfirmedWithClock_go_orderRel f ch₁ ch₂ hps _ (start + ·) 0 (ch₁.drop start) (ch₂.drop start) hdr

private def mapMergedBar (f : OrderEmb A B) (m : MergedBar A) : MergedBar B :=
  ⟨mapBarEmb f m.range, m.source, m.lowAt, m.highAt⟩

private def mapLocalFractal (f : OrderEmb A B) (lf : LocalFractal A) : LocalFractal B :=
  ⟨lf.first, mapMergedBar f lf.left, mapMergedBar f lf.middle, mapMergedBar f lf.right, lf.kind, by
    have hk := lf.shape
    simpa [mapMergedBar, classifyTriple_emb f] using hk⟩

private theorem mapLocalFractal_extreme (f : OrderEmb A B) (lf : LocalFractal A) :
    (mapLocalFractal f lf).extreme = f.apply lf.extreme := by
  cases hk : lf.kind <;> simp [LocalFractal.extreme, mapLocalFractal, mapMergedBar, mapBarEmb, hk]

private def mapRetainedFractal (f : OrderEmb A B) (rf : RetainedFractal A) : RetainedFractal B :=
  ⟨mapLocalFractal f rf.pivot, rf.previous.map (mapLocalFractal f), by
    intro p hp
    cases hprev : rf.previous with
    | none => rw [hprev] at hp; simp at hp
    | some q =>
      rw [hprev] at hp
      simp only [Option.map_some, Option.mem_some_iff] at hp
      subst hp
      have hsep := rf.separated q (by simp [hprev])
      simpa [mapLocalFractal] using hsep⟩

private def mapPen (f : OrderEmb A B) (p : Pen A) : Pen B :=
  ⟨mapRetainedFractal f p.start, mapRetainedFractal f p.stop, by
    simp [mapRetainedFractal, p.linked]⟩

private theorem penOrderRel_mapPen (f : OrderEmb A B) (p : Pen A) :
    PenOrderRel f p (mapPen f p) :=
  ⟨rfl, (mapLocalFractal_extreme f p.start.pivot).symm, (mapLocalFractal_extreme f p.stop.pivot).symm⟩

private theorem forall₂_mapPen (f : OrderEmb A B) (ps : List (Pen A)) :
    List.Forall₂ (PenOrderRel f) ps (ps.map (mapPen f)) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons (penOrderRel_mapPen f p) ih

private theorem isChain_mapPen (f : OrderEmb A B) {ps : List (Pen A)}
    (ch : ps.IsChain penLinks) : (ps.map (mapPen f)).IsChain penLinks := by
  rw [List.isChain_map]
  exact ch.imp fun p q h => by
    simp only [penLinks, mapPen, mapRetainedFractal]
    exact congrArg (mapLocalFractal f) h

private theorem penGeometry_mapPen (f : OrderEmb A B) (d : Dir) {ps : List (Pen A)}
    (hg : penGeometry d ps) : penGeometry d (ps.map (mapPen f)) := by
  intro q hq hdir
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have hrel := penOrderRel_mapPen f p
  have hfit := hg p hp (by rwa [hrel.1])
  rcases hfit with ⟨hnear, hfar⟩
  constructor
  · rw [hrel.range, ← hrel.2.1]
    cases d <;> simp [penNear, mapBarEmb, ← hnear]
  · rw [hrel.range, ← hrel.2.2]
    cases d <;> simp [penFar, mapBarEmb, ← hfar]

private theorem penPos_mapPen (f : OrderEmb A B) {ps : List (Pen A)}
    (hpos : ∀ p ∈ ps, p.range.lo < p.range.hi) :
    ∀ q ∈ ps.map (mapPen f), q.range.lo < q.range.hi := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have hrel := penOrderRel_mapPen f p
  rw [hrel.range]
  have hlt := hpos p hp
  exact lt_iff_le_not_ge.mpr ⟨(f.le_iff _ _).2 (le_of_lt hlt), fun hle => not_le_of_gt hlt ((f.le_iff _ _).1 hle)⟩

private def embFin3 {P : Type u} [LinearOrder P] (a b c : P) (hab : a < b) (hbc : b < c) :
    OrderEmb (Fin 3) P :=
  OrderEmb.strict (fun i : Fin 3 => match i.val with | 0 => a | 1 => b | _ => c) (by
    intro i j hij
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    have hlt : iv < jv := hij
    cases iv with
    | zero =>
      cases jv with
      | zero => omega
      | succ jv' =>
        cases jv' with
        | zero => exact hab
        | succ _ => exact lt_trans hab hbc
    | succ iv' =>
      cases iv' with
      | zero =>
        cases jv with
        | zero => omega
        | succ jv' =>
          cases jv' with
          | zero => omega
          | succ _ => exact hbc
      | succ _ => omega)

private def embFin4 {P : Type u} [LinearOrder P] (g : Nat → P) (hg : ∀ i j, i < j → g i < g j) :
    OrderEmb (Fin 4) P :=
  OrderEmb.strict (fun i : Fin 4 => g i.val) (fun _ _ hij => hg _ _ hij)

private def embNat {P : Type u} [LinearOrder P] (g : Nat → P) (hg : ∀ i j, i < j → g i < g j) :
    OrderEmb Nat P :=
  OrderEmb.strict g hg

private def embId {A : Type u} [LinearOrder A] : OrderEmb A A :=
  OrderEmb.strict id (fun _ _ h => h)

private theorem forall₂_append {α β : Type*} {R : α → β → Prop}
    {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

private theorem mem_inits_exists_take {α : Type*} {l pref : List α} (h : pref ∈ l.inits) :
    ∃ j ≤ l.length, pref = l.take j := by
  induction l generalizing pref with
  | nil =>
    simp only [List.inits, List.mem_singleton] at h
    exact ⟨0, le_rfl, h⟩
  | cons a tl ih =>
    simp only [List.inits, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih hq
      exact ⟨j + 1, Nat.succ_le_succ hj, rfl⟩

private theorem inits_eq_map_take_succ {α : Type*} (l : List α) :
    l.inits = (List.range (l.length + 1)).map (fun j => l.take j) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.inits, List.length_cons, List.range_succ_eq_map, List.map_cons, List.take_zero,
      List.map_map, Function.comp_def, List.take_succ_cons, ih]

private theorem forall₂_filter_seg_isSome (f : OrderEmb A B)
    {l₁ : List (Segment A)} {l₂ : List (Segment B)}
    (h : List.Forall₂ (SegOrderRel f) l₁ l₂) :
    List.Forall₂ (SegOrderRel f)
      (l₁.filter (fun s => s.endedBy.isSome))
      (l₂.filter (fun s => s.endedBy.isSome)) := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih =>
    simp only [List.filter_cons, hs.2.1]
    split_ifs
    · exact .cons hs ih
    · exact ih

private theorem forall₂_filter_seg_endAt (f : OrderEmb A B) (i : Nat)
    {l₁ : List (Segment A)} {l₂ : List (Segment B)}
    (h : List.Forall₂ (SegOrderRel f) l₁ l₂) :
    List.Forall₂ (SegOrderRel f)
      (l₁.filter (fun s => s.endedBy.isSome && s.firstPen + 3 + s.more.length == i))
      (l₂.filter (fun s => s.endedBy.isSome && s.firstPen + 3 + s.more.length == i)) := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih =>
    simp only [List.filter_cons, hs.1, hs.2.1, hs.2.2.2.1]
    split_ifs
    · exact .cons hs ih
    · exact ih

private theorem findSome?_inits_append_of_some {α β : Type*} (f : List α → Option β)
    {pref suf : List α} {x : β}
    (h : pref.inits.findSome? f = some x) :
    (pref ++ suf).inits.findSome? f = some x := by
  have hpre : pref.inits <+: (pref ++ suf).inits := by
    rw [List.inits_append]
    exact List.prefix_append _ _
  obtain ⟨tail, htail⟩ := hpre
  rw [← htail, List.findSome?_append, h]
  rfl

private theorem atTimeMain_none_of_length_lt_six {A : Type u} [LinearOrder A]
    {ps : List (Pen A)} (hlen : ps.length < 6) : atTimeMain ps = none := by
  unfold atTimeMain
  cases ps with
  | nil => rfl
  | cons a rest =>
    dsimp only
    rw [List.findSome?_eq_none_iff]
    intro n hn
    simp only [List.mem_map, List.mem_range] at hn
    rcases hn with ⟨k, hk, rfl⟩
    have hdrop_len : ((a :: rest).drop (3 + 2 * k)).length < 3 := by
      simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
    have hbr : segmentBreak .main a.dir ((a :: rest).take (3 + 2 * k)) ((a :: rest).drop (3 + 2 * k)) = none := by
      unfold segmentBreak
      cases h1 : (stdFeatureSeq a.dir (featureSeq a.dir ((a :: rest).take (3 + 2 * k)))).getLast? with
      | none => rfl
      | some l =>
        cases h2 : (a :: rest).drop (3 + 2 * k) with
        | nil => rfl
        | cons f r1 =>
          cases r1 with
          | nil => rfl
          | cons s r2 =>
            cases r2 with
            | nil => rfl
            | cons t r3 => rw [h2] at hdrop_len; simp at hdrop_len; omega
    simp [hbr]

private theorem segmentOfPens_some_props {A : Type u} [LinearOrder A]
    {start : Nat} {r : Option SegTermKind} {ps : List (Pen A)} {s : Segment A}
    (h : segmentOfPens start r ps = some s) :
    s.firstPen = start ∧ s.endedBy = r ∧ 3 + s.more.length = ps.length ∧
    ∀ start', ∃ s', segmentOfPens start' r ps = some s' ∧ s'.more.length = s.more.length := by
  cases ps with
  | nil => simp [segmentOfPens] at h
  | cons a l1 =>
    cases l1 with
    | nil => simp [segmentOfPens] at h
    | cons b l2 =>
      cases l2 with
      | nil => simp [segmentOfPens] at h
      | cons c mo =>
        unfold segmentOfPens at h
        dsimp only at h
        split_ifs at h with hc
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨rfl, rfl, by simp; omega, fun start' => ?_⟩
        unfold segmentOfPens
        dsimp only
        rw [dite_eq_left hc]
        exact ⟨_, rfl, rfl⟩

end OrderSim

/-! ### 构造族定理：不同起点分离、端点标准化不相连、段内严格极值与各层延迟无界 -/

section Group6

private def fin3Bot (x : Fin 3) (hx : x < 2) (i : Nat) : LocalFractal (Fin 3) :=
  mkVertex .up x 2 i (by simpa using hx)

private def fin3Top (x : Fin 3) (hx : 0 < x) (i : Nat) : LocalFractal (Fin 3) :=
  mkVertex .down x 0 i (by simpa using hx)

private def waveTailFracs3 (i : Nat) : Nat → List (LocalFractal (Fin 3))
  | 0 => []
  | m + 1 =>
    fin3Top 1 (by decide) i ::
    fin3Bot 0 (by decide) (i + 4) ::
    fin3Top 2 (by decide) (i + 8) ::
    fin3Bot 1 (by decide) (i + 12) ::
    fin3Top 2 (by decide) (i + 16) ::
    fin3Bot 0 (by decide) (i + 20) ::
    waveTailFracs3 (i + 24) m

private def waveStartFrac3 (i : Nat) : RetainedFractal (Fin 3) :=
  ⟨fin3Bot 0 (by decide) i, none, by simp⟩

private def wavePens3 (m : Nat) : List (Pen (Fin 3)) :=
  connectPivots (waveStartFrac3 0) (waveTailFracs3 4 m)

private theorem waveTail_props (m i : Nat) (prev : RetainedFractal (Fin 3))
    (hpk : prev.pivot.kind = .bottom) (hpx : prev.pivot.extreme = 0)
    (hpf : prev.pivot.first + 4 ≤ i) :
    let ps := connectPivots prev (waveTailFracs3 i m)
    ps.length = 6 * m ∧
    ps.IsChain penLinks ∧
    (∀ d', penGeometry d' ps) ∧
    (∀ prev2 i2, prev2.pivot.kind = .bottom → prev2.pivot.extreme = 0 → prev2.pivot.first + 4 ≤ i2 →
      List.Forall₂ (PenOrderRel embId) ps (connectPivots prev2 (waveTailFracs3 i2 m))) ∧
    (∀ k, k ≤ m →
      List.Forall₂ (PenOrderRel embId) (ps.drop (6 * k)) (wavePens3 (m - k))) ∧
    (∀ k, k ≤ m →
      List.Forall₂ (PenOrderRel embId) (ps.take (6 * k)) (wavePens3 k)) := by
  have hstep : ∀ (m : Nat) (i : Nat) (prev : RetainedFractal (Fin 3))
      (_ : prev.pivot.kind = .bottom) (_ : prev.pivot.extreme = 0) (_ : prev.pivot.first + 4 ≤ i),
      let ps := connectPivots prev (waveTailFracs3 i m)
      ps.length = 6 * m ∧
      ps.IsChain penLinks ∧
      (∀ d', penGeometry d' ps) ∧
      (∀ prev2 i2, prev2.pivot.kind = .bottom → prev2.pivot.extreme = 0 → prev2.pivot.first + 4 ≤ i2 →
        List.Forall₂ (PenOrderRel embId) ps (connectPivots prev2 (waveTailFracs3 i2 m))) := by
    intro m
    induction m with
    | zero =>
      intro i prev _ _ _
      refine ⟨rfl, List.isChain_nil, fun _ _ h => by simp [waveTailFracs3, connectPivots] at h, ?_⟩
      intro prev2 i2 _ _ _
      exact .nil
    | succ m ih =>
      intro i prev hpk hpx hpf
      have hsep0 : prev.pivot.kind ≠ (fin3Top 1 (by decide) i).kind ∧ prev.pivot.first + 3 ≤ (fin3Top 1 (by decide) i).first := by
        refine ⟨by rw [hpk]; simp [fin3Top, mkVertex_kind], by simp [fin3Top, mkVertex_first]; omega⟩
      let r0 : RetainedFractal (Fin 3) := ⟨fin3Top 1 (by decide) i, some prev.pivot, by simpa using hsep0⟩
      have hsep1 : r0.pivot.kind ≠ (fin3Bot 0 (by decide) (i + 4)).kind ∧ r0.pivot.first + 3 ≤ (fin3Bot 0 (by decide) (i + 4)).first :=
        ⟨by simp [r0, fin3Top, fin3Bot, mkVertex_kind], by simp [r0, fin3Top, fin3Bot, mkVertex_first]⟩
      let r1 : RetainedFractal (Fin 3) := ⟨fin3Bot 0 (by decide) (i + 4), some r0.pivot, by simpa using hsep1⟩
      have hsep2 : r1.pivot.kind ≠ (fin3Top 2 (by decide) (i + 8)).kind ∧ r1.pivot.first + 3 ≤ (fin3Top 2 (by decide) (i + 8)).first :=
        ⟨by simp [r1, fin3Top, fin3Bot, mkVertex_kind], by simp [r1, fin3Top, fin3Bot, mkVertex_first]⟩
      let r2 : RetainedFractal (Fin 3) := ⟨fin3Top 2 (by decide) (i + 8), some r1.pivot, by simpa using hsep2⟩
      have hsep3 : r2.pivot.kind ≠ (fin3Bot 1 (by decide) (i + 12)).kind ∧ r2.pivot.first + 3 ≤ (fin3Bot 1 (by decide) (i + 12)).first :=
        ⟨by simp [r2, fin3Top, fin3Bot, mkVertex_kind], by simp [r2, fin3Top, fin3Bot, mkVertex_first]⟩
      let r3 : RetainedFractal (Fin 3) := ⟨fin3Bot 1 (by decide) (i + 12), some r2.pivot, by simpa using hsep3⟩
      have hsep4 : r3.pivot.kind ≠ (fin3Top 2 (by decide) (i + 16)).kind ∧ r3.pivot.first + 3 ≤ (fin3Top 2 (by decide) (i + 16)).first :=
        ⟨by simp [r3, fin3Top, fin3Bot, mkVertex_kind], by simp [r3, fin3Top, fin3Bot, mkVertex_first]⟩
      let r4 : RetainedFractal (Fin 3) := ⟨fin3Top 2 (by decide) (i + 16), some r3.pivot, by simpa using hsep4⟩
      have hsep5 : r4.pivot.kind ≠ (fin3Bot 0 (by decide) (i + 20)).kind ∧ r4.pivot.first + 3 ≤ (fin3Bot 0 (by decide) (i + 20)).first :=
        ⟨by simp [r4, fin3Top, fin3Bot, mkVertex_kind], by simp [r4, fin3Top, fin3Bot, mkVertex_first]⟩
      let r5 : RetainedFractal (Fin 3) := ⟨fin3Bot 0 (by decide) (i + 20), some r4.pivot, by simpa using hsep5⟩
      let p0 : Pen (Fin 3) := ⟨prev, r0, rfl⟩
      let p1 : Pen (Fin 3) := ⟨r0, r1, rfl⟩
      let p2 : Pen (Fin 3) := ⟨r1, r2, rfl⟩
      let p3 : Pen (Fin 3) := ⟨r2, r3, rfl⟩
      let p4 : Pen (Fin 3) := ⟨r3, r4, rfl⟩
      let p5 : Pen (Fin 3) := ⟨r4, r5, rfl⟩
      have hunf : connectPivots prev (waveTailFracs3 i (m + 1)) =
          p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: connectPivots r5 (waveTailFracs3 (i + 24) m) := by
        simp only [waveTailFracs3]
        rw [connectPivots_cons_of_sep prev _ _ hsep0,
            connectPivots_cons_of_sep r0 _ _ hsep1,
            connectPivots_cons_of_sep r1 _ _ hsep2,
            connectPivots_cons_of_sep r2 _ _ hsep3,
            connectPivots_cons_of_sep r3 _ _ hsep4,
            connectPivots_cons_of_sep r4 _ _ hsep5]
      obtain ⟨hlen_t, hch_t, hgeom_t, hrel_t⟩ :=
        ih (i + 24) r5 (by simp [r5, fin3Bot, mkVertex_kind]) (by simp [r5, fin3Bot, mkVertex_extreme])
          (by simp [r5, fin3Bot, mkVertex_first])
      have hch_all : (p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: connectPivots r5 (waveTailFracs3 (i + 24) m)).IsChain penLinks := by
        have hch5 : (p5 :: connectPivots r5 (waveTailFracs3 (i + 24) m)).IsChain penLinks := by
          cases htail : connectPivots r5 (waveTailFracs3 (i + 24) m) with
          | nil => exact List.isChain_singleton _
          | cons q qs =>
            have hhead : q.start = r5 := by
              cases m with
              | zero => simp [waveTailFracs3, connectPivots] at htail
              | succ m' =>
                simp only [waveTailFracs3] at htail
                have hs : r5.pivot.kind ≠ (fin3Top 1 (by decide) (i + 24)).kind ∧
                    r5.pivot.first + 3 ≤ (fin3Top 1 (by decide) (i + 24)).first :=
                  ⟨by simp [r5, fin3Bot, fin3Top, mkVertex_kind], by simp [r5, fin3Bot, fin3Top, mkVertex_first]⟩
                rw [connectPivots_cons_of_sep r5 _ _ hs] at htail
                exact congrArg Pen.start (List.cons.inj htail).1.symm
            rw [htail] at hch_t
            exact List.isChain_cons_cons.mpr ⟨by simp [penLinks, p5, hhead], hch_t⟩
        exact List.isChain_cons_cons.mpr ⟨rfl,
          List.isChain_cons_cons.mpr ⟨rfl,
          List.isChain_cons_cons.mpr ⟨rfl,
          List.isChain_cons_cons.mpr ⟨rfl,
          List.isChain_cons_cons.mpr ⟨rfl, hch5⟩⟩⟩⟩⟩
      have hgeom6 : ∀ d', penGeometry d' [p0, p1, p2, p3, p4, p5] := by
        intro d' q hq hdir
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · have hd : p0.dir = .up := by simp [Pen.dir, p0, hpk]
          cases d'
          · exact absurd hd hdir
          · simp [penFits, penNear, penFar, Pen.range, p0, r0, fin3Top, mkVertex_extreme, hpx]
        · have hd : p1.dir = .down := by simp [Pen.dir, p1, r0, fin3Top, mkVertex_kind]
          cases d'
          · simp [penFits, penNear, penFar, Pen.range, p1, r0, r1, fin3Top, fin3Bot, mkVertex_extreme]
          · exact absurd hd hdir
        · have hd : p2.dir = .up := by simp [Pen.dir, p2, r1, fin3Bot, mkVertex_kind]
          cases d'
          · exact absurd hd hdir
          · simp [penFits, penNear, penFar, Pen.range, p2, r1, r2, fin3Top, fin3Bot, mkVertex_extreme]
        · have hd : p3.dir = .down := by simp [Pen.dir, p3, r2, fin3Top, mkVertex_kind]
          cases d'
          · simp [penFits, penNear, penFar, Pen.range, p3, r2, r3, fin3Top, fin3Bot, mkVertex_extreme]
          · exact absurd hd hdir
        · have hd : p4.dir = .up := by simp [Pen.dir, p4, r3, fin3Bot, mkVertex_kind]
          cases d'
          · exact absurd hd hdir
          · simp [penFits, penNear, penFar, Pen.range, p4, r3, r4, fin3Top, fin3Bot, mkVertex_extreme]
        · have hd : p5.dir = .down := by simp [Pen.dir, p5, r4, fin3Top, mkVertex_kind]
          cases d'
          · simp [penFits, penNear, penFar, Pen.range, p5, r4, r5, fin3Top, fin3Bot, mkVertex_extreme]
          · exact absurd hd hdir
      refine ⟨by rw [hunf]; simp [hlen_t]; omega, by rw [hunf]; exact hch_all, ?_, ?_⟩
      · intro d' q hq hdir
        rw [hunf] at hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | hq
        · exact hgeom6 d' p0 (by simp) hdir
        · exact hgeom6 d' p1 (by simp) hdir
        · exact hgeom6 d' p2 (by simp) hdir
        · exact hgeom6 d' p3 (by simp) hdir
        · exact hgeom6 d' p4 (by simp) hdir
        · exact hgeom6 d' p5 (by simp) hdir
        · exact hgeom_t d' q hq hdir
      · intro prev2 i2 hpk2 hpx2 hpf2
        have hsep0' : prev2.pivot.kind ≠ (fin3Top 1 (by decide) i2).kind ∧ prev2.pivot.first + 3 ≤ (fin3Top 1 (by decide) i2).first := by
          refine ⟨by rw [hpk2]; simp [fin3Top, mkVertex_kind], by simp [fin3Top, mkVertex_first]; omega⟩
        let r0' : RetainedFractal (Fin 3) := ⟨fin3Top 1 (by decide) i2, some prev2.pivot, by simpa using hsep0'⟩
        have hsep1' : r0'.pivot.kind ≠ (fin3Bot 0 (by decide) (i2 + 4)).kind ∧ r0'.pivot.first + 3 ≤ (fin3Bot 0 (by decide) (i2 + 4)).first :=
          ⟨by simp [r0', fin3Top, fin3Bot, mkVertex_kind], by simp [r0', fin3Top, fin3Bot, mkVertex_first]⟩
        let r1' : RetainedFractal (Fin 3) := ⟨fin3Bot 0 (by decide) (i2 + 4), some r0'.pivot, by simpa using hsep1'⟩
        have hsep2' : r1'.pivot.kind ≠ (fin3Top 2 (by decide) (i2 + 8)).kind ∧ r1'.pivot.first + 3 ≤ (fin3Top 2 (by decide) (i2 + 8)).first :=
          ⟨by simp [r1', fin3Top, fin3Bot, mkVertex_kind], by simp [r1', fin3Top, fin3Bot, mkVertex_first]⟩
        let r2' : RetainedFractal (Fin 3) := ⟨fin3Top 2 (by decide) (i2 + 8), some r1'.pivot, by simpa using hsep2'⟩
        have hsep3' : r2'.pivot.kind ≠ (fin3Bot 1 (by decide) (i2 + 12)).kind ∧ r2'.pivot.first + 3 ≤ (fin3Bot 1 (by decide) (i2 + 12)).first :=
          ⟨by simp [r2', fin3Top, fin3Bot, mkVertex_kind], by simp [r2', fin3Top, fin3Bot, mkVertex_first]⟩
        let r3' : RetainedFractal (Fin 3) := ⟨fin3Bot 1 (by decide) (i2 + 12), some r2'.pivot, by simpa using hsep3'⟩
        have hsep4' : r3'.pivot.kind ≠ (fin3Top 2 (by decide) (i2 + 16)).kind ∧ r3'.pivot.first + 3 ≤ (fin3Top 2 (by decide) (i2 + 16)).first :=
          ⟨by simp [r3', fin3Top, fin3Bot, mkVertex_kind], by simp [r3', fin3Top, fin3Bot, mkVertex_first]⟩
        let r4' : RetainedFractal (Fin 3) := ⟨fin3Top 2 (by decide) (i2 + 16), some r3'.pivot, by simpa using hsep4'⟩
        have hsep5' : r4'.pivot.kind ≠ (fin3Bot 0 (by decide) (i2 + 20)).kind ∧ r4'.pivot.first + 3 ≤ (fin3Bot 0 (by decide) (i2 + 20)).first :=
          ⟨by simp [r4', fin3Top, fin3Bot, mkVertex_kind], by simp [r4', fin3Top, fin3Bot, mkVertex_first]⟩
        let r5' : RetainedFractal (Fin 3) := ⟨fin3Bot 0 (by decide) (i2 + 20), some r4'.pivot, by simpa using hsep5'⟩
        have hunf2 : connectPivots prev2 (waveTailFracs3 i2 (m + 1)) =
            ⟨prev2, r0', rfl⟩ :: ⟨r0', r1', rfl⟩ :: ⟨r1', r2', rfl⟩ :: ⟨r2', r3', rfl⟩ ::
            ⟨r3', r4', rfl⟩ :: ⟨r4', r5', rfl⟩ :: connectPivots r5' (waveTailFracs3 (i2 + 24) m) := by
          simp only [waveTailFracs3]
          rw [connectPivots_cons_of_sep prev2 _ _ hsep0',
              connectPivots_cons_of_sep r0' _ _ hsep1',
              connectPivots_cons_of_sep r1' _ _ hsep2',
              connectPivots_cons_of_sep r2' _ _ hsep3',
              connectPivots_cons_of_sep r3' _ _ hsep4',
              connectPivots_cons_of_sep r4' _ _ hsep5']
        rw [hunf, hunf2]
        refine .cons ⟨by simp [Pen.dir, p0, hpk, hpk2], by simp [embId, OrderEmb.strict, p0, hpx, hpx2],
            by simp [embId, OrderEmb.strict, p0, r0, r0', fin3Top, mkVertex_extreme]⟩
          (.cons ⟨by simp [Pen.dir, p1, r0, r0', fin3Top, mkVertex_kind],
              by simp [embId, OrderEmb.strict, p1, r0, r0', fin3Top, mkVertex_extreme],
              by simp [embId, OrderEmb.strict, p1, r1, r1', fin3Bot, mkVertex_extreme]⟩
          (.cons ⟨by simp [Pen.dir, p2, r1, r1', fin3Bot, mkVertex_kind],
              by simp [embId, OrderEmb.strict, p2, r1, r1', fin3Bot, mkVertex_extreme],
              by simp [embId, OrderEmb.strict, p2, r2, r2', fin3Top, mkVertex_extreme]⟩
          (.cons ⟨by simp [Pen.dir, p3, r2, r2', fin3Top, mkVertex_kind],
              by simp [embId, OrderEmb.strict, p3, r2, r2', fin3Top, mkVertex_extreme],
              by simp [embId, OrderEmb.strict, p3, r3, r3', fin3Bot, mkVertex_extreme]⟩
          (.cons ⟨by simp [Pen.dir, p4, r3, r3', fin3Bot, mkVertex_kind],
              by simp [embId, OrderEmb.strict, p4, r3, r3', fin3Bot, mkVertex_extreme],
              by simp [embId, OrderEmb.strict, p4, r4, r4', fin3Top, mkVertex_extreme]⟩
          (.cons ⟨by simp [Pen.dir, p5, r4, r4', fin3Top, mkVertex_kind],
              by simp [embId, OrderEmb.strict, p5, r4, r4', fin3Top, mkVertex_extreme],
              by simp [embId, OrderEmb.strict, p5, r5, r5', fin3Bot, mkVertex_extreme]⟩
          (hrel_t r5' (i2 + 24) (by simp [r5', fin3Bot, mkVertex_kind])
            (by simp [r5', fin3Bot, mkVertex_extreme])
            (by simp [r5', fin3Bot, mkVertex_first])))))))
  obtain ⟨hlen, hch, hgeom, hrel⟩ := hstep m i prev hpk hpx hpf
  have hdrop_eq : ∀ (k m i : Nat) (prev : RetainedFractal (Fin 3)),
      k ≤ m → prev.pivot.kind = .bottom → prev.pivot.extreme = 0 → prev.pivot.first + 4 ≤ i →
      List.Forall₂ (PenOrderRel embId) ((connectPivots prev (waveTailFracs3 i m)).drop (6 * k)) (wavePens3 (m - k)) := by
    intro k
    induction k with
    | zero =>
      intro m i prev _ hpk' hpx' hpf'
      simp only [Nat.mul_zero, List.drop_zero, Nat.sub_zero, wavePens3]
      exact (hstep m i prev hpk' hpx' hpf').2.2.2 (waveStartFrac3 0) 4
        (by simp [waveStartFrac3, fin3Bot, mkVertex_kind])
        (by simp [waveStartFrac3, fin3Bot, mkVertex_extreme])
        (by simp [waveStartFrac3, fin3Bot, mkVertex_first])
    | succ k ihk =>
      intro m i prev hk' hpk' hpx' hpf'
      cases m with
      | zero => omega
      | succ m' =>
        have hsep0 : prev.pivot.kind ≠ (fin3Top 1 (by decide) i).kind ∧ prev.pivot.first + 3 ≤ (fin3Top 1 (by decide) i).first :=
          ⟨by rw [hpk']; simp [fin3Top, mkVertex_kind], by simp [fin3Top, mkVertex_first]; omega⟩
        let r0 : RetainedFractal (Fin 3) := ⟨fin3Top 1 (by decide) i, some prev.pivot, by simpa using hsep0⟩
        have hsep1 : r0.pivot.kind ≠ (fin3Bot 0 (by decide) (i + 4)).kind ∧ r0.pivot.first + 3 ≤ (fin3Bot 0 (by decide) (i + 4)).first :=
          ⟨by simp [r0, fin3Top, fin3Bot, mkVertex_kind], by simp [r0, fin3Top, fin3Bot, mkVertex_first]⟩
        let r1 : RetainedFractal (Fin 3) := ⟨fin3Bot 0 (by decide) (i + 4), some r0.pivot, by simpa using hsep1⟩
        have hsep2 : r1.pivot.kind ≠ (fin3Top 2 (by decide) (i + 8)).kind ∧ r1.pivot.first + 3 ≤ (fin3Top 2 (by decide) (i + 8)).first :=
          ⟨by simp [r1, fin3Top, fin3Bot, mkVertex_kind], by simp [r1, fin3Top, fin3Bot, mkVertex_first]⟩
        let r2 : RetainedFractal (Fin 3) := ⟨fin3Top 2 (by decide) (i + 8), some r1.pivot, by simpa using hsep2⟩
        have hsep3 : r2.pivot.kind ≠ (fin3Bot 1 (by decide) (i + 12)).kind ∧ r2.pivot.first + 3 ≤ (fin3Bot 1 (by decide) (i + 12)).first :=
          ⟨by simp [r2, fin3Top, fin3Bot, mkVertex_kind], by simp [r2, fin3Top, fin3Bot, mkVertex_first]⟩
        let r3 : RetainedFractal (Fin 3) := ⟨fin3Bot 1 (by decide) (i + 12), some r2.pivot, by simpa using hsep3⟩
        have hsep4 : r3.pivot.kind ≠ (fin3Top 2 (by decide) (i + 16)).kind ∧ r3.pivot.first + 3 ≤ (fin3Top 2 (by decide) (i + 16)).first :=
          ⟨by simp [r3, fin3Top, fin3Bot, mkVertex_kind], by simp [r3, fin3Top, fin3Bot, mkVertex_first]⟩
        let r4 : RetainedFractal (Fin 3) := ⟨fin3Top 2 (by decide) (i + 16), some r3.pivot, by simpa using hsep4⟩
        have hsep5 : r4.pivot.kind ≠ (fin3Bot 0 (by decide) (i + 20)).kind ∧ r4.pivot.first + 3 ≤ (fin3Bot 0 (by decide) (i + 20)).first :=
          ⟨by simp [r4, fin3Top, fin3Bot, mkVertex_kind], by simp [r4, fin3Top, fin3Bot, mkVertex_first]⟩
        let r5 : RetainedFractal (Fin 3) := ⟨fin3Bot 0 (by decide) (i + 20), some r4.pivot, by simpa using hsep5⟩
        have hunf : connectPivots prev (waveTailFracs3 i (m' + 1)) =
            ⟨prev, r0, rfl⟩ :: ⟨r0, r1, rfl⟩ :: ⟨r1, r2, rfl⟩ :: ⟨r2, r3, rfl⟩ ::
            ⟨r3, r4, rfl⟩ :: ⟨r4, r5, rfl⟩ :: connectPivots r5 (waveTailFracs3 (i + 24) m') := by
          simp only [waveTailFracs3]
          rw [connectPivots_cons_of_sep prev _ _ hsep0,
              connectPivots_cons_of_sep r0 _ _ hsep1,
              connectPivots_cons_of_sep r1 _ _ hsep2,
              connectPivots_cons_of_sep r2 _ _ hsep3,
              connectPivots_cons_of_sep r3 _ _ hsep4,
              connectPivots_cons_of_sep r4 _ _ hsep5]
        have hdrop6 : (connectPivots prev (waveTailFracs3 i (m' + 1))).drop (6 * (k + 1)) =
            (connectPivots r5 (waveTailFracs3 (i + 24) m')).drop (6 * k) := by
          rw [hunf, show 6 * (k + 1) = 6 + 6 * k by omega, ← List.drop_drop]
          rfl
        rw [hdrop6, Nat.succ_sub_succ]
        exact ihk m' (i + 24) r5 (by omega)
          (by simp [r5, fin3Bot, mkVertex_kind])
          (by simp [r5, fin3Bot, mkVertex_extreme])
          (by simp [r5, fin3Bot, mkVertex_first])
  refine ⟨hlen, hch, hgeom, hrel, fun k hk => hdrop_eq k m i prev hk hpk hpx hpf, ?_⟩
  · intro k hk
    have htake_eq : ∀ (k m i : Nat) (prev : RetainedFractal (Fin 3)),
        k ≤ m → prev.pivot.kind = .bottom → prev.pivot.extreme = 0 → prev.pivot.first + 4 ≤ i →
        List.Forall₂ (PenOrderRel embId) ((connectPivots prev (waveTailFracs3 i m)).take (6 * k)) (wavePens3 k) := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ _ _; exact .nil
      | succ k ihk =>
        intro m i prev hk' hpk' hpx' hpf'
        cases m with
        | zero => omega
        | succ m' =>
          have hsep0 : prev.pivot.kind ≠ (fin3Top 1 (by decide) i).kind ∧ prev.pivot.first + 3 ≤ (fin3Top 1 (by decide) i).first :=
            ⟨by rw [hpk']; simp [fin3Top, mkVertex_kind], by simp [fin3Top, mkVertex_first]; omega⟩
          let r0 : RetainedFractal (Fin 3) := ⟨fin3Top 1 (by decide) i, some prev.pivot, by simpa using hsep0⟩
          have hsep1 : r0.pivot.kind ≠ (fin3Bot 0 (by decide) (i + 4)).kind ∧ r0.pivot.first + 3 ≤ (fin3Bot 0 (by decide) (i + 4)).first :=
            ⟨by simp [r0, fin3Top, fin3Bot, mkVertex_kind], by simp [r0, fin3Top, fin3Bot, mkVertex_first]⟩
          let r1 : RetainedFractal (Fin 3) := ⟨fin3Bot 0 (by decide) (i + 4), some r0.pivot, by simpa using hsep1⟩
          have hsep2 : r1.pivot.kind ≠ (fin3Top 2 (by decide) (i + 8)).kind ∧ r1.pivot.first + 3 ≤ (fin3Top 2 (by decide) (i + 8)).first :=
            ⟨by simp [r1, fin3Top, fin3Bot, mkVertex_kind], by simp [r1, fin3Top, fin3Bot, mkVertex_first]⟩
          let r2 : RetainedFractal (Fin 3) := ⟨fin3Top 2 (by decide) (i + 8), some r1.pivot, by simpa using hsep2⟩
          have hsep3 : r2.pivot.kind ≠ (fin3Bot 1 (by decide) (i + 12)).kind ∧ r2.pivot.first + 3 ≤ (fin3Bot 1 (by decide) (i + 12)).first :=
            ⟨by simp [r2, fin3Top, fin3Bot, mkVertex_kind], by simp [r2, fin3Top, fin3Bot, mkVertex_first]⟩
          let r3 : RetainedFractal (Fin 3) := ⟨fin3Bot 1 (by decide) (i + 12), some r2.pivot, by simpa using hsep3⟩
          have hsep4 : r3.pivot.kind ≠ (fin3Top 2 (by decide) (i + 16)).kind ∧ r3.pivot.first + 3 ≤ (fin3Top 2 (by decide) (i + 16)).first :=
            ⟨by simp [r3, fin3Top, fin3Bot, mkVertex_kind], by simp [r3, fin3Top, fin3Bot, mkVertex_first]⟩
          let r4 : RetainedFractal (Fin 3) := ⟨fin3Top 2 (by decide) (i + 16), some r3.pivot, by simpa using hsep4⟩
          have hsep5 : r4.pivot.kind ≠ (fin3Bot 0 (by decide) (i + 20)).kind ∧ r4.pivot.first + 3 ≤ (fin3Bot 0 (by decide) (i + 20)).first :=
            ⟨by simp [r4, fin3Top, fin3Bot, mkVertex_kind], by simp [r4, fin3Top, fin3Bot, mkVertex_first]⟩
          let r5 : RetainedFractal (Fin 3) := ⟨fin3Bot 0 (by decide) (i + 20), some r4.pivot, by simpa using hsep5⟩
          have hunf : connectPivots prev (waveTailFracs3 i (m' + 1)) =
              ⟨prev, r0, rfl⟩ :: ⟨r0, r1, rfl⟩ :: ⟨r1, r2, rfl⟩ :: ⟨r2, r3, rfl⟩ ::
              ⟨r3, r4, rfl⟩ :: ⟨r4, r5, rfl⟩ :: connectPivots r5 (waveTailFracs3 (i + 24) m') := by
            simp only [waveTailFracs3]
            rw [connectPivots_cons_of_sep prev _ _ hsep0,
                connectPivots_cons_of_sep r0 _ _ hsep1,
                connectPivots_cons_of_sep r1 _ _ hsep2,
                connectPivots_cons_of_sep r2 _ _ hsep3,
                connectPivots_cons_of_sep r3 _ _ hsep4,
                connectPivots_cons_of_sep r4 _ _ hsep5]
          have hrel_same := (hstep (k + 1) i prev hpk' hpx' hpf').2.2.2 (waveStartFrac3 0) 4
            (by simp [waveStartFrac3, fin3Bot, mkVertex_kind])
            (by simp [waveStartFrac3, fin3Bot, mkVertex_extreme])
            (by simp [waveStartFrac3, fin3Bot, mkVertex_first])
          have htk_same := forall₂_take hrel_same 6
          have h6_1 : (connectPivots prev (waveTailFracs3 i (m' + 1))).take (6 * (k + 1)) =
              (connectPivots prev (waveTailFracs3 i (k + 1))).take 6 ++
              (connectPivots r5 (waveTailFracs3 (i + 24) m')).take (6 * k) := by
            rw [hunf, show 6 * (k + 1) = 6 + 6 * k by omega]
            simp only [waveTailFracs3]
            rw [connectPivots_cons_of_sep prev _ _ hsep0,
                connectPivots_cons_of_sep r0 _ _ hsep1,
                connectPivots_cons_of_sep r1 _ _ hsep2,
                connectPivots_cons_of_sep r2 _ _ hsep3,
                connectPivots_cons_of_sep r3 _ _ hsep4,
                connectPivots_cons_of_sep r4 _ _ hsep5]
            simp only [show 6 + 6 * k = (6 * k) + 6 by omega, List.take_succ_cons, List.take_zero,
              List.cons_append, List.nil_append]
            rfl
          have h6_2 : wavePens3 (k + 1) = (wavePens3 (k + 1)).take 6 ++ (wavePens3 (k + 1)).drop 6 :=
            (List.take_append_drop 6 _).symm
          have hdrop_rel : List.Forall₂ (PenOrderRel embId) (wavePens3 k) ((wavePens3 (k + 1)).drop 6) := by
            have hd := hdrop_eq 1 (k + 1) 4 (waveStartFrac3 0) (by omega)
              (by simp [waveStartFrac3, fin3Bot, mkVertex_kind])
              (by simp [waveStartFrac3, fin3Bot, mkVertex_extreme])
              (by simp [waveStartFrac3, fin3Bot, mkVertex_first])
            have hsym : ∀ {l₁ l₂ : List (Pen (Fin 3))},
                List.Forall₂ (PenOrderRel embId) l₁ l₂ → List.Forall₂ (PenOrderRel embId) l₂ l₁ := by
              intro l₁ l₂ h
              induction h with
              | nil => exact .nil
              | cons ha _ ih => exact .cons ⟨ha.1.symm, ha.2.1.symm, ha.2.2.symm⟩ ih
            simpa [wavePens3] using hsym hd
          have htrans : ∀ {l₁ l₂ l₃ : List (Pen (Fin 3))},
              List.Forall₂ (PenOrderRel embId) l₁ l₂ →
              List.Forall₂ (PenOrderRel embId) l₂ l₃ →
              List.Forall₂ (PenOrderRel embId) l₁ l₃ := by
            intro l₁ l₂ l₃ h1 h2
            induction h1 generalizing l₃ with
            | nil => cases h2; exact .nil
            | cons ha _ ih =>
              cases h2 with
              | cons hb h2' =>
                exact .cons ⟨ha.1.trans hb.1, ha.2.1.trans hb.2.1, ha.2.2.trans hb.2.2⟩ (ih h2')
          rw [h6_1, h6_2]
          exact forall₂_append htk_same
            (htrans (ihk m' (i + 24) r5 (by omega)
              (by simp [r5, fin3Bot, mkVertex_kind])
              (by simp [r5, fin3Bot, mkVertex_extreme])
              (by simp [r5, fin3Bot, mkVertex_first])) hdrop_rel)
    exact htake_eq k m i prev hk hpk hpx hpf

private theorem wavePens3_length (m : Nat) : (wavePens3 m).length = 6 * m :=
  (waveTail_props m 4 (waveStartFrac3 0)
    (by simp [waveStartFrac3, fin3Bot, mkVertex_kind])
    (by simp [waveStartFrac3, fin3Bot, mkVertex_extreme])
    (by simp [waveStartFrac3, fin3Bot, mkVertex_first])).1

private theorem wavePens3_chain (m : Nat) : (wavePens3 m).IsChain penLinks :=
  (waveTail_props m 4 (waveStartFrac3 0)
    (by simp [waveStartFrac3, fin3Bot, mkVertex_kind])
    (by simp [waveStartFrac3, fin3Bot, mkVertex_extreme])
    (by simp [waveStartFrac3, fin3Bot, mkVertex_first])).2.1

private theorem wavePens3_geom (m : Nat) : ∀ d', penGeometry d' (wavePens3 m) :=
  (waveTail_props m 4 (waveStartFrac3 0)
    (by simp [waveStartFrac3, fin3Bot, mkVertex_kind])
    (by simp [waveStartFrac3, fin3Bot, mkVertex_extreme])
    (by simp [waveStartFrac3, fin3Bot, mkVertex_first])).2.2.1

private theorem wavePens3_drop_rel (m k : Nat) (hk : k ≤ m) :
    List.Forall₂ (PenOrderRel embId) ((wavePens3 m).drop (6 * k)) (wavePens3 (m - k)) :=
  (waveTail_props m 4 (waveStartFrac3 0)
    (by simp [waveStartFrac3, fin3Bot, mkVertex_kind])
    (by simp [waveStartFrac3, fin3Bot, mkVertex_extreme])
    (by simp [waveStartFrac3, fin3Bot, mkVertex_first])).2.2.2.2.1 k hk

private theorem wavePens3_take_rel (m k : Nat) (hk : k ≤ m) :
    List.Forall₂ (PenOrderRel embId) ((wavePens3 m).take (6 * k)) (wavePens3 k) :=
  (waveTail_props m 4 (waveStartFrac3 0)
    (by simp [waveStartFrac3, fin3Bot, mkVertex_kind])
    (by simp [waveStartFrac3, fin3Bot, mkVertex_extreme])
    (by simp [waveStartFrac3, fin3Bot, mkVertex_first])).2.2.2.2.2 k hk

private theorem forall₂_penOrderRel_trans {A : Type u} [LinearOrder A]
    {l₁ l₂ l₃ : List (Pen A)}
    (h1 : List.Forall₂ (PenOrderRel embId) l₁ l₂)
    (h2 : List.Forall₂ (PenOrderRel embId) l₂ l₃) :
    List.Forall₂ (PenOrderRel embId) l₁ l₃ := by
  induction h1 generalizing l₃ with
  | nil => cases h2; exact .nil
  | cons ha _ ih =>
    cases h2 with
    | cons hb h2' =>
      exact .cons ⟨ha.1.trans hb.1, ha.2.1.trans hb.2.1, ha.2.2.trans hb.2.2⟩ (ih h2')

private theorem forall₂_penOrderRel_refl {A : Type u} [LinearOrder A] (l : List (Pen A)) :
    List.Forall₂ (PenOrderRel embId) l l := by
  induction l with
  | nil => exact .nil
  | cons p ps ih => exact .cons ⟨rfl, rfl, rfl⟩ ih

private theorem wavePens3_step1_eval :
    (match (wavePens3 1).inits.findSome? atTimeMain with
     | some (3, .noGap, 2, h, 0) => decide (h.dir = .down ∧ h.start.pivot.extreme = 2 ∧ h.stop.pivot.extreme = 1)
     | _ => false) = true := by decide +kernel

private theorem wavePens3_step1_seg0_eval :
    (segmentOfPens 0 (some .noGap) ((wavePens3 1).take 3)).isSome = true := by decide +kernel

private theorem wavePens3_step1_seg7_eval :
    (segmentOfPens 0 (some .noGap) (((wavePens3 2).drop 2).take 7)).isSome = true := by decide +kernel

private theorem wavePens3_step2_seg5_eval :
    (segmentOfPens 0 (some .noGap) (((wavePens3 2).drop 3).take 5)).isSome = true := by decide +kernel

private def waveQs1 (m : Nat) : List (Pen (Fin 3)) :=
  match (wavePens3 m).inits.findSome? atTimeMain with
  | some (n, r, k, h, e) =>
    let tail := h :: ((wavePens3 m).drop (n + 1)).drop e
    (if r = .noGap then editConfirmOnce (k - e) tail else (tail, 0)).1
  | none => []

private theorem wavePens3_m2_stop_eval :
    (waveQs1 2).inits.findSome? atTimeMain = none := by decide +kernel

private theorem wavePens3_m3_step2_eval :
    (match ((waveQs1 3).take 12).inits.findSome? atTimeMain with
     | some (3, .noGap, 8, h, 4) => decide (h.dir = .up ∧ h.start.pivot.extreme = 0 ∧ h.stop.pivot.extreme = 1)
     | _ => false) = true := by decide +kernel

private theorem wavePens3_m3_sh1_eval :
    (match (wavePens3 3).inits.findSome? atTimeMain with
     | some (3, .noGap, 2, h, 0) => (editConfirmOnce 2 (h :: (wavePens3 3).drop 4)).2 == 2
     | _ => false) = true := by decide +kernel

private def WavePosInv (base : Nat) (pos : Nat → Nat) : Prop :=
  (pos 0 = base ∨ pos 0 + 4 = base) ∧ ∀ v, 0 < v → pos v = base + v

private theorem wavePens3_seg_some_base (M base : Nat)
    (hdiv : 6 ∣ base) (hbd : base + 6 ≤ 6 * M) :
    ∃ s, segmentOfPens base (some .noGap) (((wavePens3 M).drop base).take 3) = some s ∧
      s.firstPen + 3 + s.more.length = base + 3 := by
  obtain ⟨q, rfl⟩ := hdiv
  have hq : q + 1 ≤ M := by omega
  have hrel_dr := wavePens3_drop_rel M q (by omega)
  have hrel_tk := forall₂_take (forall₂_penOrderRel_trans (forall₂_take hrel_dr (6 * 1)) (wavePens3_take_rel (M - q) 1 (by omega))) 3
  rw [List.take_take] at hrel_tk
  have hmin : min 3 (6 * 1) = 3 := rfl
  rw [hmin] at hrel_tk
  have hseg := segmentOfPens_orderRel embId (6 * q) (some .noGap)
    (((wavePens3_chain M).drop (6 * q)).take 3) ((wavePens3_chain 1).take 3) hrel_tk
  have hsome := wavePens3_step1_seg0_eval
  cases h2 : segmentOfPens 0 (some .noGap) ((wavePens3 1).take 3) with
  | none => rw [h2] at hsome; simp at hsome
  | some s2 =>
    obtain ⟨_, _, hlen_s2, hall2⟩ := segmentOfPens_some_props h2
    obtain ⟨s2', hs2', hmo2'⟩ := hall2 (6 * q)
    have hlen_t : ((wavePens3 1).take 3).length = 3 := by simp [wavePens3_length]
    cases h1 : segmentOfPens (6 * q) (some .noGap) (((wavePens3 M).drop (6 * q)).take 3) with
    | none => rw [h1, hs2'] at hseg; exact False.elim hseg
    | some s1 =>
      rw [h1, hs2'] at hseg
      exact ⟨s1, rfl, by
        have hfp : s1.firstPen = 6 * q := hseg.1.trans (segmentOfPens_some_props hs2').1
        have hmo : s1.more.length = s2.more.length := hseg.2.2.2.1.trans hmo2'
        omega⟩

private theorem wavePens3_seg_some_minus4 (M base : Nat)
    (hdiv : 6 ∣ base) (hpos : 6 ≤ base) (hbd : base + 6 ≤ 6 * M) :
    ∃ s, segmentOfPens (base - 4) (some .noGap) (((wavePens3 M).drop (base - 4)).take 7) = some s ∧
      s.firstPen + 3 + s.more.length = base + 3 := by
  obtain ⟨q, rfl⟩ := hdiv
  have hq1 : 1 ≤ q := by omega
  have hq2 : q + 1 ≤ M := by omega
  have hsub : 6 * q - 4 = 6 * (q - 1) + 2 := by omega
  rw [hsub]
  have hrel_dr := wavePens3_drop_rel M (q - 1) (by omega)
  have hrel_2 := forall₂_penOrderRel_trans (forall₂_take hrel_dr (6 * 2)) (wavePens3_take_rel (M - (q - 1)) 2 (by omega))
  have hrel_sl : List.Forall₂ (PenOrderRel embId)
      (((wavePens3 M).drop (6 * (q - 1) + 2)).take 7) (((wavePens3 2).drop 2).take 7) := by
    have h1 := forall₂_take (forall₂_drop hrel_2 2) 7
    have heq : ((((wavePens3 M).drop (6 * (q - 1))).take (6 * 2)).drop 2).take 7 =
        ((wavePens3 M).drop (6 * (q - 1) + 2)).take 7 := by
      rw [List.drop_take, List.take_take, List.drop_drop]
      have : min 7 (6 * 2 - 2) = 7 := rfl
      rw [this]
    simpa [heq] using h1
  have hseg := segmentOfPens_orderRel embId (6 * (q - 1) + 2) (some .noGap)
    (((wavePens3_chain M).drop (6 * (q - 1) + 2)).take 7) (((wavePens3_chain 2).drop 2).take 7) hrel_sl
  have hsome := wavePens3_step1_seg7_eval
  cases h2 : segmentOfPens 0 (some .noGap) (((wavePens3 2).drop 2).take 7) with
  | none => rw [h2] at hsome; simp at hsome
  | some s2 =>
    obtain ⟨_, _, hlen_s2, hall2⟩ := segmentOfPens_some_props h2
    obtain ⟨s2', hs2', hmo2'⟩ := hall2 (6 * (q - 1) + 2)
    have hlen_t : (((wavePens3 2).drop 2).take 7).length = 7 := by simp [wavePens3_length]
    cases h1 : segmentOfPens (6 * (q - 1) + 2) (some .noGap) (((wavePens3 M).drop (6 * (q - 1) + 2)).take 7) with
    | none => rw [h1, hs2'] at hseg; exact False.elim hseg
    | some s1 =>
      rw [h1, hs2'] at hseg
      exact ⟨s1, rfl, by
        have hfp : s1.firstPen = 6 * (q - 1) + 2 := hseg.1.trans (segmentOfPens_some_props hs2').1
        have hmo : s1.more.length = s2.more.length := hseg.2.2.2.1.trans hmo2'
        omega⟩

private theorem wavePens3_seg_some_step2 (M base : Nat)
    (hdiv : 6 ∣ base) (hbd : base + 12 ≤ 6 * M) :
    ∃ s, segmentOfPens (base + 3) (some .noGap) (((wavePens3 M).drop (base + 3)).take 5) = some s ∧
      s.firstPen + 3 + s.more.length = base + 8 := by
  obtain ⟨q, rfl⟩ := hdiv
  have hq : q + 2 ≤ M := by omega
  have hrel_dr := wavePens3_drop_rel M q (by omega)
  have hrel_2 := forall₂_penOrderRel_trans (forall₂_take hrel_dr (6 * 2)) (wavePens3_take_rel (M - q) 2 (by omega))
  have hrel_sl : List.Forall₂ (PenOrderRel embId)
      (((wavePens3 M).drop (6 * q + 3)).take 5) (((wavePens3 2).drop 3).take 5) := by
    have h1 := forall₂_take (forall₂_drop hrel_2 3) 5
    have heq : ((((wavePens3 M).drop (6 * q)).take (6 * 2)).drop 3).take 5 =
        ((wavePens3 M).drop (6 * q + 3)).take 5 := by
      rw [List.drop_take, List.take_take, List.drop_drop]
      have : min 5 (6 * 2 - 3) = 5 := rfl
      rw [this]
    simpa [heq] using h1
  have hseg := segmentOfPens_orderRel embId (6 * q + 3) (some .noGap)
    (((wavePens3_chain M).drop (6 * q + 3)).take 5) (((wavePens3_chain 2).drop 3).take 5) hrel_sl
  have hsome := wavePens3_step2_seg5_eval
  cases h2 : segmentOfPens 0 (some .noGap) (((wavePens3 2).drop 3).take 5) with
  | none => rw [h2] at hsome; simp at hsome
  | some s2 =>
    obtain ⟨_, _, hlen_s2, hall2⟩ := segmentOfPens_some_props h2
    obtain ⟨s2', hs2', hmo2'⟩ := hall2 (6 * q + 3)
    have hlen_t : (((wavePens3 2).drop 3).take 5).length = 5 := by simp [wavePens3_length]
    cases h1 : segmentOfPens (6 * q + 3) (some .noGap) (((wavePens3 M).drop (6 * q + 3)).take 5) with
    | none => rw [h1, hs2'] at hseg; exact False.elim hseg
    | some s1 =>
      rw [h1, hs2'] at hseg
      exact ⟨s1, rfl, by
        have hfp : s1.firstPen = 6 * q + 3 := hseg.1.trans (segmentOfPens_some_props hs2').1
        have hmo : s1.more.length = s2.more.length := hseg.2.2.2.1.trans hmo2'
        omega⟩

private theorem wavePens3_walkMain_spec (M : Nat) :
    ∀ (m : Nat) (base : Nat) (pos : Nat → Nat) (rest : List (Pen (Fin 3))) (fuel : Nat),
      6 ∣ base → base + 6 * m = 6 * M →
      WavePosInv base pos →
      rest.IsChain penLinks →
      List.Forall₂ (PenOrderRel embId) rest (wavePens3 m) →
      rest.length ≤ fuel →
      let cs := (segmentTrace.walkMain (wavePens3 M) pos rest fuel).filter (fun s => s.endedBy.isSome)
      2 * ((m - 1) / 2) ≤ cs.length ∧
      ∀ s ∈ cs, (s.firstPen + 3 + s.more.length) % 12 = (base + 3) % 12 ∨
                (s.firstPen + 3 + s.more.length) % 12 = (base + 8) % 12 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro base pos rest fuel hdiv hsum hpos hch hrel hfuel
    have hlen_rest : rest.length = 6 * m := hrel.length_eq.trans (wavePens3_length m)
    match m with
    | 0 =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      cases fuel with
      | zero => simp [segmentTrace.walkMain]
      | succ f =>
        simp [segmentTrace.walkMain, atTimeMain, segmentOfPens]
    | 1 =>
      have hf1 : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨f1, rfl⟩ := hf1
      have hw := winnerMain_orderRel embId hch (wavePens3_chain 1) hrel
      have hev := wavePens3_step1_eval
      cases hw2 : (wavePens3 1).inits.findSome? atTimeMain with
      | none => rw [hw2] at hev; simp at hev
      | some t2 =>
        rw [hw2] at hev
        rcases t2 with ⟨n2, r2, k2, h2, e2⟩
        cases n2 with
        | zero => simp at hev
        | succ a => cases a with | zero => simp at hev | succ b => cases b with | zero => simp at hev | succ c => cases c with | succ _ => simp at hev | zero =>
        cases r2 with
        | secondFractal => simp at hev
        | noGap =>
        cases k2 with
        | zero => simp at hev
        | succ a => cases a with | zero => simp at hev | succ b => cases b with | succ _ => simp at hev | zero =>
        cases e2 with
        | succ _ => simp at hev
        | zero =>
        cases hw1 : rest.inits.findSome? atTimeMain with
        | none => rw [hw1, hw2] at hw; exact False.elim hw
        | some t1 =>
          rw [hw1, hw2] at hw
          rcases t1 with ⟨n1, r1, k1, h1, e1⟩
          rcases hw with ⟨rfl, rfl, rfl, _, rfl, _, _, _⟩
          have hstep1_seg : ∃ s1, segmentOfPens (pos 0) (some .noGap)
              (((wavePens3 M).drop (pos 0)).take (pos 3 - pos 0)) = some s1 ∧
              s1.firstPen + 3 + s1.more.length = base + 3 := by
            have hpos3 : pos 3 = base + 3 := hpos.2 3 (by omega)
            rcases hpos.1 with h0 | h0
            · rw [h0, hpos3, show base + 3 - base = 3 by omega]
              exact wavePens3_seg_some_base M base hdiv (by omega)
            · have hb6 : 6 ≤ base := by obtain ⟨q, rfl⟩ := hdiv; omega
              have h0' : pos 0 = base - 4 := by omega
              rw [h0', hpos3, show base + 3 - (base - 4) = 7 by omega]
              exact wavePens3_seg_some_minus4 M base hdiv hb6 (by omega)
          obtain ⟨s1, hs1, hs1_end⟩ := hstep1_seg
          have hqs1_len : (editConfirmOnce 2 (h1 :: (rest.drop 4).drop 0)).1.length = 3 := by
            have hdrop_len : (rest.drop 4).length = 2 := by simp [hlen_rest]
            cases hd : rest.drop 4 with
            | nil => rw [hd] at hdrop_len; simp at hdrop_len
            | cons x l1 =>
              cases l1 with
              | nil => rw [hd] at hdrop_len; simp at hdrop_len
              | cons y l2 =>
                cases l2 with
                | cons _ _ => rw [hd] at hdrop_len; simp at hdrop_len
                | nil => simp [editConfirmOnce]
          have hqs1_none : (editConfirmOnce 2 (h1 :: (rest.drop 4).drop 0)).1.inits.findSome? atTimeMain = none := by
            rw [List.findSome?_eq_none_iff]
            intro pref hpref
            obtain ⟨j, _, rfl⟩ := mem_inits_exists_take hpref
            have hpl : ((editConfirmOnce 2 (h1 :: (rest.drop 4).drop 0)).1.take j).length ≤ 3 := by
              simp only [List.length_take, hqs1_len]; omega
            exact atTimeMain_none_of_length_lt_six (by omega)
          have hnext_filt : ∀ pos',
              ((segmentTrace.walkMain (wavePens3 M) pos' (editConfirmOnce 2 (h1 :: (rest.drop 4).drop 0)).1 f1).filter
                (fun s => s.endedBy.isSome)) = [] := by
            intro pos'
            cases f1 with
            | zero => rfl
            | succ f2 =>
              unfold segmentTrace.walkMain
              rw [hqs1_none]
              dsimp only
              split
              · rfl
              · rename_i n _
                cases hsg : segmentOfPens (pos' 0) none (((wavePens3 M).drop (pos' 0)).take (pos' n - pos' 0)) with
                | none => rfl
                | some sg =>
                  have hnone := (segmentOfPens_some_props hsg).2.1
                  simp [hnone]
          have hs1_is : s1.endedBy = some .noGap := (segmentOfPens_some_props hs1).2.1
          simp only [segmentTrace.walkMain, hw1, ite_true, Nat.sub_zero, hs1, List.filter_cons, hs1_is,
            Option.isSome_some, hnext_filt]
          exact ⟨by omega, fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs; left; rw [hs1_end]⟩
    | 2 =>
      have hf1 : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨f1, rfl⟩ := hf1
      have hw1_6 := winnerMain_orderRel embId (hch.take 6) (wavePens3_chain 1)
        (forall₂_penOrderRel_trans (forall₂_take hrel 6) (wavePens3_take_rel 2 1 (by omega)))
      have hev := wavePens3_step1_eval
      cases hw2_1 : (wavePens3 1).inits.findSome? atTimeMain with
      | none => rw [hw2_1] at hev; simp at hev
      | some t2 =>
        rw [hw2_1] at hev
        rcases t2 with ⟨n2, r2, k2, h2, e2⟩
        cases n2 with | zero => simp at hev | succ a => cases a with | zero => simp at hev | succ b => cases b with | zero => simp at hev | succ c => cases c with | succ _ => simp at hev | zero =>
        cases r2 with | secondFractal => simp at hev | noGap =>
        cases k2 with | zero => simp at hev | succ a => cases a with | zero => simp at hev | succ b => cases b with | succ _ => simp at hev | zero =>
        cases e2 with | succ _ => simp at hev | zero =>
        cases hw1_tk : (rest.take 6).inits.findSome? atTimeMain with
        | none => rw [hw1_tk, hw2_1] at hw1_6; exact False.elim hw1_6
        | some t1 =>
          rw [hw1_tk, hw2_1] at hw1_6
          rcases t1 with ⟨n1, r1, k1, h1, e1⟩
          rcases hw1_6 with ⟨rfl, rfl, rfl, _, rfl, _, _, _⟩
          have hw1 : rest.inits.findSome? atTimeMain = some (3, .noGap, 2, h1, 0) := by
            have := findSome?_inits_append_of_some atTimeMain (suf := rest.drop 6) hw1_tk
            rwa [List.take_append_drop] at this
          have hw_full := winnerMain_orderRel embId hch (wavePens3_chain 2) hrel
          cases hw2_full : (wavePens3 2).inits.findSome? atTimeMain with
          | none => rw [hw1, hw2_full] at hw_full; exact False.elim hw_full
          | some t2f =>
            rw [hw1, hw2_full] at hw_full
            rcases t2f with ⟨n2f, r2f, k2f, h2f, e2f⟩
            rcases hw_full with ⟨rfl, rfl, rfl, _, rfl, hch1_t, hch2_t, hrel_t⟩
            have hedit := editConfirmOnce_orderRel embId (2 - 0) hch1_t hch2_t hrel_t
            have hqs2_eq : (editConfirmOnce (2 - 0) (h2f :: ((wavePens3 2).drop 4).drop 0)).1 = waveQs1 2 := by
              unfold waveQs1; rw [hw2_full]; simp
            have hq1_none : (editConfirmOnce (2 - 0) (h1 :: (rest.drop 4).drop 0)).1.inits.findSome? atTimeMain = none := by
              have hwq := winnerMain_orderRel embId hedit.2.1 hedit.2.2.1 hedit.2.2.2
              rw [hqs2_eq, wavePens3_m2_stop_eval] at hwq
              cases hq1 : (editConfirmOnce (2 - 0) (h1 :: (rest.drop 4).drop 0)).1.inits.findSome? atTimeMain with
              | none => rfl
              | some _ => rw [hq1] at hwq; exact False.elim hwq
            have hstep1_seg : ∃ s1, segmentOfPens (pos 0) (some .noGap)
                (((wavePens3 M).drop (pos 0)).take (pos 3 - pos 0)) = some s1 ∧
                s1.firstPen + 3 + s1.more.length = base + 3 := by
              have hpos3 : pos 3 = base + 3 := hpos.2 3 (by omega)
              rcases hpos.1 with h0 | h0
              · rw [h0, hpos3, show base + 3 - base = 3 by omega]
                exact wavePens3_seg_some_base M base hdiv (by omega)
              · have hb6 : 6 ≤ base := by obtain ⟨q, rfl⟩ := hdiv; omega
                have h0' : pos 0 = base - 4 := by omega
                rw [h0', hpos3, show base + 3 - (base - 4) = 7 by omega]
                exact wavePens3_seg_some_minus4 M base hdiv hb6 (by omega)
            obtain ⟨s1, hs1, hs1_end⟩ := hstep1_seg
            have hs1_is : s1.endedBy = some .noGap := (segmentOfPens_some_props hs1).2.1
            have hnext_filt : ∀ pos',
                ((segmentTrace.walkMain (wavePens3 M) pos' (editConfirmOnce 2 (h1 :: (rest.drop 4).drop 0)).1 f1).filter
                  (fun s => s.endedBy.isSome)) = [] := by
              intro pos'
              cases f1 with
              | zero => rfl
              | succ f2 =>
                unfold segmentTrace.walkMain
                rw [hq1_none]
                dsimp only
                split
                · rfl
                · rename_i n _
                  cases hsg : segmentOfPens (pos' 0) none (((wavePens3 M).drop (pos' 0)).take (pos' n - pos' 0)) with
                  | none => rfl
                  | some sg =>
                    have hnone := (segmentOfPens_some_props hsg).2.1
                    simp [hnone]
            simp only [segmentTrace.walkMain, hw1, ite_true, Nat.sub_zero, hs1, List.filter_cons, hs1_is,
              Option.isSome_some, hnext_filt]
            exact ⟨by omega, fun s hs => by
              simp only [List.mem_singleton] at hs; subst hs; left; rw [hs1_end]⟩
    | m' + 3 =>
      have hf2 : ∃ f2, fuel = f2 + 2 := ⟨fuel - 2, by omega⟩
      obtain ⟨f2, rfl⟩ := hf2
      -- Step 1: rest.take 6 determines winnerMain
      have hrel_6 : List.Forall₂ (PenOrderRel embId) (rest.take 6) (wavePens3 1) :=
        forall₂_penOrderRel_trans (forall₂_take hrel 6) (wavePens3_take_rel (m' + 3) 1 (by omega))
      have hw1_6 := winnerMain_orderRel embId (hch.take 6) (wavePens3_chain 1) hrel_6
      have hev1 := wavePens3_step1_eval
      cases hw2_1 : (wavePens3 1).inits.findSome? atTimeMain with
      | none => rw [hw2_1] at hev1; simp at hev1
      | some t2 =>
        rw [hw2_1] at hev1
        rcases t2 with ⟨n2, r2, k2, h2, e2⟩
        cases n2 with | zero => simp at hev1 | succ a => cases a with | zero => simp at hev1 | succ b => cases b with | zero => simp at hev1 | succ c => cases c with | succ _ => simp at hev1 | zero =>
        cases r2 with | secondFractal => simp at hev1 | noGap =>
        cases k2 with | zero => simp at hev1 | succ a => cases a with | zero => simp at hev1 | succ b => cases b with | succ _ => simp at hev1 | zero =>
        cases e2 with | succ _ => simp at hev1 | zero =>
        cases hw1_tk : (rest.take 6).inits.findSome? atTimeMain with
        | none => rw [hw1_tk, hw2_1] at hw1_6; exact False.elim hw1_6
        | some t1 =>
          rw [hw1_tk, hw2_1] at hw1_6
          rcases t1 with ⟨n1, r1, k1, h1, e1⟩
          rcases hw1_6 with ⟨rfl, rfl, rfl, hh1_rel, rfl, _, _, _⟩
          have hw1 : rest.inits.findSome? atTimeMain = some (3, .noGap, 2, h1, 0) := by
            have := findSome?_inits_append_of_some atTimeMain (suf := rest.drop 6) hw1_tk
            rwa [List.take_append_drop] at this
          -- Also compare rest with wavePens3 (m'+3) via winnerMain_orderRel to get chain & rel on tail1
          have hw_m := winnerMain_orderRel embId hch (wavePens3_chain (m' + 3)) hrel
          cases hw_ref : (wavePens3 (m' + 3)).inits.findSome? atTimeMain with
          | none => rw [hw1, hw_ref] at hw_m; exact False.elim hw_m
          | some tref =>
            rw [hw1, hw_ref] at hw_m
            rcases tref with ⟨nref, rref, kref, href, eref⟩
            rcases hw_m with ⟨rfl, rfl, rfl, _, rfl, hch1_t1, hchref_t1, hrel_t1⟩
            -- Step 1 editConfirmOnce 2 on tail1: verify sh1 = 2 and qs1.take 12 matches (waveQs1 3).take 12
            have hedit1 := editConfirmOnce_orderRel embId (2 - 0) hch1_t1 hchref_t1 hrel_t1
            -- Also compare rest.take 18 with wavePens3 3 to get sh1 = 2 and qs1.take 12 relation!
            have hrel_18 : List.Forall₂ (PenOrderRel embId) (rest.take 18) (wavePens3 3) :=
              forall₂_penOrderRel_trans (forall₂_take hrel 18) (wavePens3_take_rel (m' + 3) 3 (by omega))
            have hw1_18 : (rest.take 18).inits.findSome? atTimeMain = some (3, .noGap, 2, h1, 0) := by
              have h18_eq : (rest.take 18).take 6 = rest.take 6 := by rw [List.take_take]; rfl
              have := findSome?_inits_append_of_some atTimeMain (suf := (rest.take 18).drop 6) (h18_eq ▸ hw1_tk)
              rwa [List.take_append_drop] at this
            have hw_3 := winnerMain_orderRel embId (hch.take 18) (wavePens3_chain 3) hrel_18
            cases hw3_ref : (wavePens3 3).inits.findSome? atTimeMain with
            | none => rw [hw1_18, hw3_ref] at hw_3; exact False.elim hw_3
            | some t3 =>
              rw [hw1_18, hw3_ref] at hw_3
              rcases t3 with ⟨n3, r3, k3, h3w, e3⟩
              rcases hw_3 with ⟨rfl, rfl, rfl, _, rfl, hch1_3, hch3_3, hrel_3⟩
              have hedit_3 := editConfirmOnce_orderRel embId (2 - 0) hch1_3 hch3_3 hrel_3
              -- editConfirmOnce 2 only inspects positions 0..4, so on (rest.take 18) vs rest it gives same sh and matching prefix!
              have hsh1_eq : ∀ (x : Pen (Fin 3)) (l : List (Pen (Fin 3))), 4 ≤ l.length →
                  (editConfirmOnce 2 (x :: l)).2 = (editConfirmOnce 2 (x :: l.take 14)).2 ∧
                  ((editConfirmOnce 2 (x :: l)).1).take 12 = ((editConfirmOnce 2 (x :: l.take 14)).1).take 12 ∧
                  ((editConfirmOnce 2 (x :: l)).2 = 2 → ((editConfirmOnce 2 (x :: l)).1).drop 3 = l.drop 4) ∧
                  (editConfirmOnce 2 (x :: l)).1.length + (editConfirmOnce 2 (x :: l)).2 = l.length + 1 := by
                intro x l hl
                cases l with
                | nil => simp at hl
                | cons a1 l1 =>
                  cases l1 with
                  | nil => simp at hl
                  | cons a2 l2 =>
                    cases l2 with
                    | nil => simp at hl
                    | cons a3 l3 =>
                      cases l3 with
                      | nil => simp at hl
                      | cons a4 l4 =>
                        simp only [List.take_succ_cons, editConfirmOnce]
                        by_cases hc : a2.range.contains a4.range
                        · rw [ite_eq_left hc, ite_eq_left hc]
                          cases hs : splicePen? a2 a4 with
                          | none => simp [List.take_take, Nat.add_comm]
                          | some g => simp [List.take_take, Nat.add_comm]; omega
                        · rw [ite_eq_right hc, ite_eq_right hc]
                          simp [List.take_take, Nat.add_comm]
              have hlen_dr4 : 4 ≤ (rest.drop 4).length := by simp [hlen_rest]; omega
              have htake14 : (rest.take 18).drop 4 = (rest.drop 4).take 14 := by rw [List.drop_take]
              obtain ⟨hsh1_18, hqs1_tk12, hqs1_dr3, hqs1_len⟩ := hsh1_eq h1 (rest.drop 4) hlen_dr4
              -- Check sh1 = 2 on wavePens3 3 using wavePens3_m3_sh1_eval
              have hsh1_3_val : (editConfirmOnce 2 (h3w :: ((wavePens3 3).drop 4).drop 0)).2 = 2 := by
                have hsh_check := wavePens3_m3_sh1_eval
                rw [hw3_ref] at hsh_check
                simpa [beq_iff_eq] using hsh_check
              have hsh1 : (editConfirmOnce 2 (h1 :: (rest.drop 4).drop 0)).2 = 2 := by
                have h1' : (editConfirmOnce 2 (h1 :: (rest.drop 4).drop 0)).2 =
                    (editConfirmOnce 2 (h1 :: ((rest.take 18).drop 4).drop 0)).2 := by
                  simpa [htake14] using hsh1_18
                rw [h1', hedit_3.1, hsh1_3_val]
              -- Step 1 segment emission
              have hstep1_seg : ∃ s1, segmentOfPens (pos 0) (some .noGap)
                  (((wavePens3 M).drop (pos 0)).take (pos 3 - pos 0)) = some s1 ∧
                  s1.firstPen + 3 + s1.more.length = base + 3 := by
                have hpos3 : pos 3 = base + 3 := hpos.2 3 (by omega)
                rcases hpos.1 with h0 | h0
                · rw [h0, hpos3, show base + 3 - base = 3 by omega]
                  exact wavePens3_seg_some_base M base hdiv (by omega)
                · have hb6 : 6 ≤ base := by obtain ⟨q, rfl⟩ := hdiv; omega
                  have h0' : pos 0 = base - 4 := by omega
                  rw [h0', hpos3, show base + 3 - (base - 4) = 7 by omega]
                  exact wavePens3_seg_some_minus4 M base hdiv hb6 (by omega)
              obtain ⟨s1, hs1, hs1_end⟩ := hstep1_seg
              have hs1_is : s1.endedBy = some .noGap := (segmentOfPens_some_props hs1).2.1
              -- Step 2: qs1.take 12 matches (waveQs1 3).take 12
              set qs1 := (editConfirmOnce 2 (h1 :: (rest.drop 4).drop 0)).1
              have hch_qs1 : qs1.IsChain penLinks := hedit1.2.1
              have hqs1_eq_wqs1 : (editConfirmOnce 2 (h3w :: ((wavePens3 3).drop 4).drop 0)).1 = waveQs1 3 := by
                unfold waveQs1; rw [hw3_ref]; simp
              have hrel_qs1_12 : List.Forall₂ (PenOrderRel embId) (qs1.take 12) ((waveQs1 3).take 12) := by
                have h1' : qs1.take 12 = ((editConfirmOnce 2 (h1 :: ((rest.take 18).drop 4).drop 0)).1).take 12 := by
                  simpa [qs1, htake14] using hqs1_tk12
                rw [h1', ← hqs1_eq_wqs1]
                exact forall₂_take hedit_3.2.2.2 12
              have hw2_12 := winnerMain_orderRel embId (hch_qs1.take 12)
                (hqs1_eq_wqs1 ▸ hedit_3.2.2.1.take 12) hrel_qs1_12
              have hev2 := wavePens3_m3_step2_eval
              cases hw2_ref : ((waveQs1 3).take 12).inits.findSome? atTimeMain with
              | none => rw [hw2_ref] at hev2; simp at hev2
              | some t2s =>
                rw [hw2_ref] at hev2
                rcases t2s with ⟨n2s, r2s, k2s, h2s, e2s⟩
                cases n2s with | zero => simp at hev2 | succ a => cases a with | zero => simp at hev2 | succ b => cases b with | zero => simp at hev2 | succ c => cases c with | succ _ => simp at hev2 | zero =>
                cases r2s with | secondFractal => simp at hev2 | noGap =>
                cases k2s with | zero => simp at hev2 | succ a => cases a with | zero => simp at hev2 | succ b => cases b with | zero => simp at hev2 | succ c => cases c with | zero => simp at hev2 | succ d => cases d with | zero => simp at hev2 | succ e => cases e with | zero => simp at hev2 | succ f => cases f with | zero => simp at hev2 | succ g => cases g with | zero => simp at hev2 | succ h => cases h with | succ _ => simp at hev2 | zero =>
                cases e2s with | zero => simp at hev2 | succ a => cases a with | zero => simp at hev2 | succ b => cases b with | zero => simp at hev2 | succ c => cases c with | zero => simp at hev2 | succ d => cases d with | succ _ => simp at hev2 | zero =>
                have hev2_p : h2s.dir = .up ∧ h2s.start.pivot.extreme = 0 ∧ h2s.stop.pivot.extreme = 1 :=
                  of_decide_eq_true hev2
                cases hw2_tk : (qs1.take 12).inits.findSome? atTimeMain with
                | none => rw [hw2_tk, hw2_ref] at hw2_12; exact False.elim hw2_12
                | some t2q =>
                  rw [hw2_tk, hw2_ref] at hw2_12
                  rcases t2q with ⟨n2q, r2q, k2q, h2q, e2q⟩
                  rcases hw2_12 with ⟨rfl, rfl, rfl, hh2q_rel, rfl, _, _, _⟩
                  have hw2 : qs1.inits.findSome? atTimeMain = some (3, .noGap, 8, h2q, 4) := by
                    have := findSome?_inits_append_of_some atTimeMain (suf := qs1.drop 12) hw2_tk
                    rwa [List.take_append_drop] at this
                  -- Obtain chain on tail2 via winnerMain_orderRel embId qs1 qs1
                  have hw2_self := winnerMain_orderRel embId hch_qs1 hch_qs1 (forall₂_penOrderRel_refl qs1)
                  rw [hw2] at hw2_self
                  have hch_tail2 : (h2q :: (qs1.drop 4).drop 4).IsChain penLinks := hw2_self.2.2.2.2.2.1
                  -- Compute (qs1.drop 4).drop 4 = rest.drop 13
                  have hqs1_drop8 : (qs1.drop 4).drop 4 = rest.drop 13 := by
                    rw [List.drop_drop]
                    have h3_eq : qs1.drop 3 = rest.drop 8 := by
                      have h1' : qs1.drop 3 = (rest.drop 4).drop 4 := by
                        simpa [qs1] using hqs1_dr3 hsh1
                      rw [h1', List.drop_drop]
                    have : qs1.drop 8 = (qs1.drop 3).drop 5 := by rw [List.drop_drop]
                    rw [this, h3_eq, List.drop_drop]
                  -- Show editConfirmOnce (8 - 4) (h2q :: (qs1.drop 4).drop 4) does NO splice (sh2 = 0)
                  have htail2_rel : List.Forall₂ (PenOrderRel embId) (h2q :: (qs1.drop 4).drop 4) (wavePens3 (m' + 1)) := by
                    rw [hqs1_drop8]
                    have hdrop12 : List.Forall₂ (PenOrderRel embId) (rest.drop 12) (wavePens3 (m' + 1)) :=
                      forall₂_penOrderRel_trans (forall₂_drop hrel 12)
                        (by simpa [show m' + 3 - 2 = m' + 1 by omega] using wavePens3_drop_rel (m' + 3) 2 (by omega))
                    cases hw_hd : wavePens3 (m' + 1) with
                    | nil =>
                      have := wavePens3_length (m' + 1); rw [hw_hd] at this; simp at this
                    | cons w0 ws =>
                      have hw0_props : w0.dir = .up ∧ w0.start.pivot.extreme = 0 ∧ w0.stop.pivot.extreme = 1 := by
                        have htk1 := wavePens3_take_rel (m' + 1) 1 (by omega)
                        rw [hw_hd] at htk1
                        have hval : ((wavePens3 1)[0]'(by simp [wavePens3_length])).dir = .up ∧
                            ((wavePens3 1)[0]'(by simp [wavePens3_length])).start.pivot.extreme = 0 ∧
                            ((wavePens3 1)[0]'(by simp [wavePens3_length])).stop.pivot.extreme = 1 := by decide +kernel
                        have hfa0 : ∀ {l₁ l₂ : List (Pen (Fin 3))} (h : List.Forall₂ (PenOrderRel embId) l₁ l₂)
                            {x y}, l₁[0]? = some x → l₂[0]? = some y → PenOrderRel embId x y := by
                          intro l₁ l₂ h x y h1 h2
                          cases h with | nil => simp at h1 | cons ha _ => simp at h1 h2; subst h1 h2; exact ha
                        have hw0_r := hfa0 htk1 (show ((w0 :: ws).take (6 * 1))[0]? = some w0 from rfl)
                          (List.getElem?_eq_getElem (by simp [wavePens3_length]))
                        exact ⟨hw0_r.1.trans hval.1,
                               hw0_r.2.1.trans hval.2.1,
                               hw0_r.2.2.trans hval.2.2⟩
                      rw [hw_hd] at hdrop12
                      cases hdr12 : rest.drop 12 with
                      | nil => rw [hdr12] at hdrop12; cases hdrop12
                      | cons r12 r13s =>
                        rw [hdr12] at hdrop12
                        have hr13 : rest.drop 13 = r13s := by
                          have := congrArg List.tail hdr12
                          simpa [List.tail_drop] using this
                        rw [hr13]
                        refine .cons ?_ (List.forall₂_cons.mp hdrop12).2
                        exact ⟨hh2q_rel.1.trans (hev2_p.1.trans hw0_props.1.symm),
                               hh2q_rel.2.1.trans (hev2_p.2.1.trans hw0_props.2.1.symm),
                               hh2q_rel.2.2.trans (hev2_p.2.2.trans hw0_props.2.2.symm)⟩
                  have hedit2_eq : editConfirmOnce (8 - 4) (h2q :: (qs1.drop 4).drop 4) =
                      (h2q :: (qs1.drop 4).drop 4, 0) := by
                    have hrel_t2 := htail2_rel
                    have hlen_t2 : (h2q :: (qs1.drop 4).drop 4).length = 6 * (m' + 1) :=
                      hrel_t2.length_eq.trans (wavePens3_length (m' + 1))
                    match m' with
                    | 0 =>
                      -- length 6: editConfirmOnce 4 sees tail of length 2 -> no splice
                      generalize hls : (h2q :: (qs1.drop 4).drop 4) = ls at hlen_t2 ⊢
                      rcases ls with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, xs⟩⟩⟩⟩⟩⟩⟩ <;>
                        simp [editConfirmOnce] at hlen_t2 ⊢
                    | m'' + 1 =>
                      -- length ≥ 12: compare positions 4 and 6 with wavePens3 2 (where [1,2].contains [0,1] = false)
                      have hrel_2 := forall₂_penOrderRel_trans (forall₂_take hrel_t2 12)
                        (wavePens3_take_rel (m'' + 2) 2 (by omega))
                      have hnot_cont : ¬ (((wavePens3 2)[4]'(by simp [wavePens3_length])).range.contains
                          ((wavePens3 2)[6]'(by simp [wavePens3_length])).range) := by decide +kernel
                      generalize hls : (h2q :: (qs1.drop 4).drop 4) = ls at hlen_t2 hrel_2 ⊢
                      rcases ls with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, xs⟩⟩⟩⟩⟩⟩⟩
                      · simp at hlen_t2
                      · simp at hlen_t2; omega
                      · simp at hlen_t2; omega
                      · simp at hlen_t2; omega
                      · simp at hlen_t2; omega
                      · simp at hlen_t2; omega
                      · simp at hlen_t2; omega
                      · simp only [editConfirmOnce]
                        have h46 : x4.range = ((wavePens3 2)[4]'(by simp [wavePens3_length])).range ∧
                            x6.range = ((wavePens3 2)[6]'(by simp [wavePens3_length])).range := by
                          have hfa : ∀ {l₁ l₂ : List (Pen (Fin 3))} (h : List.Forall₂ (PenOrderRel embId) l₁ l₂)
                              (idx : Nat) {a b}, l₁[idx]? = some a → l₂[idx]? = some b → a.range = b.range := by
                            intro l₁ l₂ h
                            induction h with
                            | nil => intro idx _ _ h1; simp at h1
                            | cons ha _ ih =>
                              intro idx a b h1 h2
                              cases idx with
                              | zero =>
                                simp at h1 h2; subst h1 h2
                                have := ha.range; simpa [mapBarEmb, embId, OrderEmb.strict] using this.symm
                              | succ k => exact ih k h1 h2
                          have h4 := hfa hrel_2 4 rfl (List.getElem?_eq_getElem (by simp [wavePens3_length]))
                          have h6 := hfa hrel_2 6 rfl (List.getElem?_eq_getElem (by simp [wavePens3_length]))
                          exact ⟨h4, h6⟩
                        rw [h46.1, h46.2, ite_eq_right hnot_cont]
                  -- Step 2 segment emission and pos2 invariant
                  let pos1 : Nat → Nat := fun v => pos (3 + v + (if 0 < v then 0 else 0) + (if 2 - 0 < v then 2 else 0))
                  have hpos1_0 : pos1 0 = base + 3 := by
                    simp only [pos1, Nat.add_zero, Nat.sub_zero]; exact hpos.2 3 (by omega)
                  have hpos1_3 : pos1 3 = base + 8 := by
                    simp only [pos1, Nat.sub_zero, show 0 < 3 by omega, show 2 < 3 by omega, ite_true]
                    exact hpos.2 8 (by omega)
                  have hstep2_seg : ∃ s2, segmentOfPens (pos1 0) (some .noGap)
                      (((wavePens3 M).drop (pos1 0)).take (pos1 3 - pos1 0)) = some s2 ∧
                      s2.firstPen + 3 + s2.more.length = base + 8 := by
                    rw [hpos1_0, hpos1_3, show base + 8 - (base + 3) = 5 by omega]
                    exact wavePens3_seg_some_step2 M base hdiv (by omega)
                  obtain ⟨s2, hs2, hs2_end⟩ := hstep2_seg
                  have hs2_is : s2.endedBy = some .noGap := (segmentOfPens_some_props hs2).2.1
                  let pos2 : Nat → Nat := fun v => pos1 (3 + v + (if 0 < v then 4 else 0) + (if 8 - 4 < v then 0 else 0))
                  have hpos2_inv : WavePosInv (base + 12) pos2 := by
                    refine ⟨Or.inr ?_, ?_⟩
                    · simp only [pos2, show ¬ (0 < 0) by omega, show ¬ (8 - 4 < 0) by omega, ite_false, Nat.add_zero]
                      rw [hpos1_3]
                    · intro v hv
                      simp only [pos2, pos1, hv, ite_true, ite_self, Nat.add_zero]
                      have hgt : 2 - 0 < 3 + v + 4 := by omega
                      rw [ite_eq_left hgt]
                      have hgt0 : 0 < 3 + (3 + v + 4) + 0 + 2 := by omega
                      rw [hpos.2 _ hgt0]; omega
                  -- Apply IH to m' + 1
                  have hlen_qs2 : (h2q :: (qs1.drop 4).drop 4).length = 6 * (m' + 1) :=
                    htail2_rel.length_eq.trans (wavePens3_length (m' + 1))
                  obtain ⟨hih_len, hih_mod⟩ := ih (m' + 1) (by omega) (base + 12) pos2
                    (h2q :: (qs1.drop 4).drop 4) f2
                    (by obtain ⟨q, rfl⟩ := hdiv; exact ⟨q + 2, by omega⟩)
                    (by omega) hpos2_inv hch_tail2 htail2_rel (by omega)
                  -- Unfold 2 steps of walkMain
                  have hunf_wm : segmentTrace.walkMain (wavePens3 M) pos rest (f2 + 2) =
                      s1 :: s2 :: segmentTrace.walkMain (wavePens3 M) pos2 (h2q :: (qs1.drop 4).drop 4) f2 := by
                    conv_lhs => unfold segmentTrace.walkMain
                    rw [hw1]
                    dsimp only
                    have hsh1' : (editConfirmOnce (2 - 0) (h1 :: (rest.drop 4).drop 0)).2 = 2 := hsh1
                    have hqs1_def : (editConfirmOnce (2 - 0) (h1 :: (rest.drop 4).drop 0)).1 = qs1 := rfl
                    simp only [ite_true]
                    rw [hsh1', hqs1_def, hs1]
                    dsimp only
                    congr 1
                    conv_lhs => unfold segmentTrace.walkMain
                    rw [hw2]
                    dsimp only
                    simp only [ite_true]
                    rw [hedit2_eq]
                    dsimp only
                    have hs2' : segmentOfPens (pos ((3 + 0 + (if 0 < 0 then 0 else 0)) + (if 2 - 0 < 0 then 2 else 0))) (some .noGap)
                        (((wavePens3 M).drop (pos ((3 + 0 + (if 0 < 0 then 0 else 0)) + (if 2 - 0 < 0 then 2 else 0)))).take
                          (pos ((3 + 3 + (if 0 < 3 then 0 else 0)) + (if 2 - 0 < 3 then 2 else 0)) -
                            pos ((3 + 0 + (if 0 < 0 then 0 else 0)) + (if 2 - 0 < 0 then 2 else 0)))) = some s2 := hs2
                    rw [hs2']
                  rw [hunf_wm]
                  simp only [List.filter_cons, hs1_is, hs2_is, Option.isSome_some, ite_true, List.length_cons]
                  refine ⟨by omega, ?_⟩
                  intro s hs
                  simp only [List.mem_cons] at hs
                  rcases hs with rfl | rfl | hs
                  · left; rw [hs1_end]
                  · right; rw [hs2_end]
                  · have hm := hih_mod s hs
                    simpa [show (base + 12 + 3) % 12 = (base + 3) % 12 by omega,
                           show (base + 12 + 8) % 12 = (base + 8) % 12 by omega] using hm

private def fin4Bot (x : Fin 4) (hx : x < 3) (i : Nat) : LocalFractal (Fin 4) :=
  mkVertex .up x 3 i (by simpa using hx)

private def fin4Top (x : Fin 4) (hx : 0 < x) (i : Nat) : LocalFractal (Fin 4) :=
  mkVertex .down x 0 i (by simpa using hx)

private def latMidFracs4 (i : Nat) : Nat → List (LocalFractal (Fin 4))
  | 0 => [fin4Bot 2 (by decide) i, fin4Top 3 (by decide) (i + 4), fin4Bot 1 (by decide) (i + 8)]
  | k + 1 =>
    fin4Bot 2 (by decide) i ::
    fin4Top 3 (by decide) (i + 4) ::
    latMidFracs4 (i + 8) k

private def latPrefixFracs4 : List (LocalFractal (Fin 4)) :=
  [fin4Top 2 (by decide) 4, fin4Bot 1 (by decide) 8, fin4Top 3 (by decide) 12]

private def latStartFrac4 : RetainedFractal (Fin 4) :=
  ⟨fin4Bot 0 (by decide) 0, none, by simp⟩

private def latPens4 (k : Nat) : List (Pen (Fin 4)) :=
  connectPivots latStartFrac4 (latPrefixFracs4 ++ latMidFracs4 16 k)

private theorem latMid_props (k i : Nat) (prev : RetainedFractal (Fin 4))
    (hpk : prev.pivot.kind = .top) (hpx : prev.pivot.extreme = 3)
    (hpf : prev.pivot.first + 4 ≤ i) :
    let ps := connectPivots prev (latMidFracs4 i k)
    ps.length = 2 * k + 3 ∧
    ps.IsChain penLinks ∧
    (∀ d', penGeometry d' ps) ∧
    (∀ p ∈ ps, p.range.lo < p.range.hi) ∧
    (∀ j (hj : j < ps.length), j < 2 * k + 2 →
      let p := ps[j]'hj
      if j % 2 = 0 then
        p.dir = .down ∧ p.start.pivot.extreme = 3 ∧ p.stop.pivot.extreme = 2 ∧ p.range = ⟨2, 3, by decide⟩
      else
        p.dir = .up ∧ p.start.pivot.extreme = 2 ∧ p.stop.pivot.extreme = 3 ∧ p.range = ⟨2, 3, by decide⟩) ∧
    (∀ (hl : 2 * k + 2 < ps.length),
     let p := ps[2 * k + 2]'hl
     p.dir = .down ∧ p.start.pivot.extreme = 3 ∧ p.stop.pivot.extreme = 1 ∧ p.range = ⟨1, 3, by decide⟩) := by
  induction k generalizing i prev with
  | zero =>
    have hsep1 : prev.pivot.kind ≠ (fin4Bot 2 (by decide) i).kind ∧ prev.pivot.first + 3 ≤ (fin4Bot 2 (by decide) i).first :=
      ⟨by rw [hpk]; simp [fin4Bot, mkVertex_kind], by simp [fin4Bot, mkVertex_first]; omega⟩
    let r1 : RetainedFractal (Fin 4) := ⟨fin4Bot 2 (by decide) i, some prev.pivot, by simpa using hsep1⟩
    have hsep2 : r1.pivot.kind ≠ (fin4Top 3 (by decide) (i + 4)).kind ∧ r1.pivot.first + 3 ≤ (fin4Top 3 (by decide) (i + 4)).first :=
      ⟨by simp [r1, fin4Bot, fin4Top, mkVertex_kind], by simp [r1, fin4Bot, fin4Top, mkVertex_first]⟩
    let r2 : RetainedFractal (Fin 4) := ⟨fin4Top 3 (by decide) (i + 4), some r1.pivot, by simpa using hsep2⟩
    have hsep3 : r2.pivot.kind ≠ (fin4Bot 1 (by decide) (i + 8)).kind ∧ r2.pivot.first + 3 ≤ (fin4Bot 1 (by decide) (i + 8)).first :=
      ⟨by simp [r2, fin4Bot, fin4Top, mkVertex_kind], by simp [r2, fin4Bot, fin4Top, mkVertex_first]⟩
    let r3 : RetainedFractal (Fin 4) := ⟨fin4Bot 1 (by decide) (i + 8), some r2.pivot, by simpa using hsep3⟩
    let p1 : Pen (Fin 4) := ⟨prev, r1, rfl⟩
    let p2 : Pen (Fin 4) := ⟨r1, r2, rfl⟩
    let p3 : Pen (Fin 4) := ⟨r2, r3, rfl⟩
    have hunf : connectPivots prev (latMidFracs4 i 0) = [p1, p2, p3] := by
      simp only [latMidFracs4]
      rw [connectPivots_cons_of_sep prev _ _ hsep1,
          connectPivots_cons_of_sep r1 _ _ hsep2,
          connectPivots_cons_of_sep r2 _ _ hsep3]
      rfl
    rw [hunf]
    refine ⟨rfl, List.isChain_cons_cons.mpr ⟨rfl, List.isChain_cons_cons.mpr ⟨rfl, List.isChain_singleton _⟩⟩, ?_, ?_, ?_, ?_⟩
    · intro d' q hq hdir
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · have hd : p1.dir = .down := by simp [Pen.dir, p1, hpk]
        cases d'
        · simp [penFits, penNear, penFar, Pen.range, p1, r1, fin4Bot, mkVertex_extreme, hpx]
        · exact absurd hd hdir
      · have hd : p2.dir = .up := by simp [Pen.dir, p2, r1, fin4Bot, mkVertex_kind]
        cases d'
        · exact absurd hd hdir
        · simp [penFits, penNear, penFar, Pen.range, p2, r1, r2, fin4Bot, fin4Top, mkVertex_extreme]
      · have hd : p3.dir = .down := by simp [Pen.dir, p3, r2, fin4Top, mkVertex_kind]
        cases d'
        · simp [penFits, penNear, penFar, Pen.range, p3, r2, r3, fin4Bot, fin4Top, mkVertex_extreme]
        · exact absurd hd hdir
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        simp [Pen.range, p1, p2, p3, r1, r2, r3, fin4Bot, fin4Top, mkVertex_extreme, hpx]
    · intro j hj hlt
      cases j with
      | zero => simp [Pen.dir, Pen.range, p1, r1, fin4Bot, mkVertex_extreme, hpk, hpx]
      | succ j' =>
        cases j' with
        | zero => simp [Pen.dir, Pen.range, p2, r1, r2, fin4Bot, fin4Top, mkVertex_kind, mkVertex_extreme]
        | succ _ => omega
    · intro _
      simp [Pen.dir, Pen.range, p3, r2, r3, fin4Bot, fin4Top, mkVertex_kind, mkVertex_extreme]
  | succ k ih =>
    have hsep1 : prev.pivot.kind ≠ (fin4Bot 2 (by decide) i).kind ∧ prev.pivot.first + 3 ≤ (fin4Bot 2 (by decide) i).first :=
      ⟨by rw [hpk]; simp [fin4Bot, mkVertex_kind], by simp [fin4Bot, mkVertex_first]; omega⟩
    let r1 : RetainedFractal (Fin 4) := ⟨fin4Bot 2 (by decide) i, some prev.pivot, by simpa using hsep1⟩
    have hsep2 : r1.pivot.kind ≠ (fin4Top 3 (by decide) (i + 4)).kind ∧ r1.pivot.first + 3 ≤ (fin4Top 3 (by decide) (i + 4)).first :=
      ⟨by simp [r1, fin4Bot, fin4Top, mkVertex_kind], by simp [r1, fin4Bot, fin4Top, mkVertex_first]⟩
    let r2 : RetainedFractal (Fin 4) := ⟨fin4Top 3 (by decide) (i + 4), some r1.pivot, by simpa using hsep2⟩
    let p1 : Pen (Fin 4) := ⟨prev, r1, rfl⟩
    let p2 : Pen (Fin 4) := ⟨r1, r2, rfl⟩
    have hunf : connectPivots prev (latMidFracs4 i (k + 1)) =
        p1 :: p2 :: connectPivots r2 (latMidFracs4 (i + 8) k) := by
      simp only [latMidFracs4]
      rw [connectPivots_cons_of_sep prev _ _ hsep1, connectPivots_cons_of_sep r1 _ _ hsep2]
    obtain ⟨hlen_t, hch_t, hgeom_t, hpos_t, hmid_t, hlast_t⟩ :=
      ih (i + 8) r2 (by simp [r2, fin4Top, mkVertex_kind]) (by simp [r2, fin4Top, mkVertex_extreme])
        (by simp [r2, fin4Top, mkVertex_first])
    rw [hunf]
    have hch_all : (p1 :: p2 :: connectPivots r2 (latMidFracs4 (i + 8) k)).IsChain penLinks := by
      cases htl : connectPivots r2 (latMidFracs4 (i + 8) k) with
      | nil => rw [htl] at hlen_t; simp at hlen_t
      | cons q qs =>
        have hq_st : q.start = r2 := by
          cases k with
          | zero =>
            simp only [latMidFracs4] at htl
            have hs : r2.pivot.kind ≠ (fin4Bot 2 (by decide) (i + 8)).kind ∧
                r2.pivot.first + 3 ≤ (fin4Bot 2 (by decide) (i + 8)).first :=
              ⟨by simp [r2, fin4Bot, fin4Top, mkVertex_kind], by simp [r2, fin4Bot, fin4Top, mkVertex_first]⟩
            rw [connectPivots_cons_of_sep r2 _ _ hs] at htl
            exact congrArg Pen.start (List.cons.inj htl).1.symm
          | succ k' =>
            simp only [latMidFracs4] at htl
            have hs : r2.pivot.kind ≠ (fin4Bot 2 (by decide) (i + 8)).kind ∧
                r2.pivot.first + 3 ≤ (fin4Bot 2 (by decide) (i + 8)).first :=
              ⟨by simp [r2, fin4Bot, fin4Top, mkVertex_kind], by simp [r2, fin4Bot, fin4Top, mkVertex_first]⟩
            rw [connectPivots_cons_of_sep r2 _ _ hs] at htl
            exact congrArg Pen.start (List.cons.inj htl).1.symm
        rw [htl] at hch_t
        exact List.isChain_cons_cons.mpr ⟨rfl, List.isChain_cons_cons.mpr ⟨by simp [penLinks, p2, hq_st], hch_t⟩⟩
    refine ⟨by simp [hlen_t]; omega, hch_all, ?_, ?_, ?_, ?_⟩
    · intro d' q hq hdir
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · have hd : p1.dir = .down := by simp [Pen.dir, p1, hpk]
        cases d'
        · simp [penFits, penNear, penFar, Pen.range, p1, r1, fin4Bot, mkVertex_extreme, hpx]
        · exact absurd hd hdir
      · have hd : p2.dir = .up := by simp [Pen.dir, p2, r1, fin4Bot, mkVertex_kind]
        cases d'
        · exact absurd hd hdir
        · simp [penFits, penNear, penFar, Pen.range, p2, r1, r2, fin4Bot, fin4Top, mkVertex_extreme]
      · exact hgeom_t d' q hq hdir
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · simp [Pen.range, p1, r1, fin4Bot, mkVertex_extreme, hpx]
      · simp [Pen.range, p2, r1, r2, fin4Bot, fin4Top, mkVertex_extreme]
      · exact hpos_t q hq
    · intro j hj hlt
      cases j with
      | zero => simp [Pen.dir, Pen.range, p1, r1, fin4Bot, mkVertex_extreme, hpk, hpx]
      | succ j' =>
        cases j' with
        | zero => simp [Pen.dir, Pen.range, p2, r1, r2, fin4Bot, fin4Top, mkVertex_kind, mkVertex_extreme]
        | succ j'' =>
          have hmod : (j'' + 2) % 2 = j'' % 2 := by omega
          simpa [hmod] using hmid_t j'' (by simp at hj; omega) (by omega)
    · intro hl
      simpa [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega] using hlast_t (by simp at hl; omega)

private theorem pushFeature_up_23_singleton (s0 x : FeatureElem (Fin 4))
    (hs0 : s0.range = ⟨2, 3, by decide⟩) (hx : x.range = ⟨2, 3, by decide⟩) :
    ∃ s1, pushFeature .up x [s0] = [s1] ∧ s1.range = ⟨2, 3, by decide⟩ := by
  unfold pushFeature
  have hinc : hasInclusion s0.range x.range := by rw [hs0, hx]; decide
  rw [ite_eq_left hinc]
  dsimp only
  unfold pushFeature
  refine ⟨_, rfl, ?_⟩
  simp [mergePair, hs0, hx]

private theorem observeBreakMain_lat_mid (i : Nat) (s0 : FeatureElem (Fin 4))
    (hs0 : s0.range = ⟨2, 3, by decide⟩) (second : List (FeatureElem (Fin 4))) (st : Bool)
    (ps : List (Pen (Fin 4)))
    (hall : ∀ p ∈ ps,
      (p.dir = .up ∧ p.start.pivot.extreme = 2 ∧ p.stop.pivot.extreme = 3 ∧ p.range = ⟨2, 3, by decide⟩) ∨
      (p.dir = .down ∧ p.start.pivot.extreme = 3 ∧ p.stop.pivot.extreme = 2 ∧ p.range = ⟨2, 3, by decide⟩)) :
    observeBreakMain .up .noGap (3 : Fin 4) (2 : Fin 4) i [s0] second false st ps = none := by
  induction ps generalizing i s0 second st with
  | nil => rfl
  | cons p ps ih =>
    have hp := hall p List.mem_cons_self
    have hrest : ∀ q ∈ ps, _ := fun q hq => hall q (List.mem_cons_of_mem _ hq)
    unfold observeBreakMain
    dsimp only
    rcases hp with ⟨hdir, hst_x, hsp_x, hrng⟩ | ⟨hdir, hst_x, hsp_x, hrng⟩
    · simp only [hdir, hsp_x, advances, ite_true]
      exact ih (i + 1) s0 hs0 _ _ hrest
    · obtain ⟨s1, hpush, hs1⟩ := pushFeature_up_23_singleton s0 ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ hs0 hrng
      simp only [hdir, hst_x, hsp_x, advances, ite_false, ite_true, reduceCtorEq, hpush]
      exact ih (i + 1) s1 hs1 _ _ hrest

private theorem observeBreakMain_lat_hit (i : Nat) (s0 : FeatureElem (Fin 4))
    (hs0 : s0.range = ⟨2, 3, by decide⟩) (second : List (FeatureElem (Fin 4))) (st : Bool)
    (ps : List (Pen (Fin 4))) (pLast : Pen (Fin 4))
    (hall : ∀ p ∈ ps,
      (p.dir = .up ∧ p.start.pivot.extreme = 2 ∧ p.stop.pivot.extreme = 3 ∧ p.range = ⟨2, 3, by decide⟩) ∨
      (p.dir = .down ∧ p.start.pivot.extreme = 3 ∧ p.stop.pivot.extreme = 2 ∧ p.range = ⟨2, 3, by decide⟩))
    (hlast : pLast.dir = .down ∧ pLast.start.pivot.extreme = 3 ∧ pLast.stop.pivot.extreme = 1) :
    observeBreakMain .up .noGap (3 : Fin 4) (2 : Fin 4) i [s0] second false st (ps ++ [pLast]) = some .noGap := by
  induction ps generalizing i s0 second st with
  | nil =>
    rw [List.nil_append]
    unfold observeBreakMain
    simp [hlast.1, hlast.2.1, hlast.2.2, advances, Dir.flip]
  | cons p ps ih =>
    have hp := hall p List.mem_cons_self
    have hrest : ∀ q ∈ ps, _ := fun q hq => hall q (List.mem_cons_of_mem _ hq)
    rw [List.cons_append]
    unfold observeBreakMain
    dsimp only
    rcases hp with ⟨hdir, hst_x, hsp_x, hrng⟩ | ⟨hdir, hst_x, hsp_x, hrng⟩
    · simp only [hdir, hsp_x, advances, ite_true]
      exact ih (i + 1) s0 hs0 _ _ hrest
    · obtain ⟨s1, hpush, hs1⟩ := pushFeature_up_23_singleton s0 ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ hs0 hrng
      simp only [hdir, hst_x, hsp_x, advances, ite_false, ite_true, reduceCtorEq, hpush]
      exact ih (i + 1) s1 hs1 _ _ hrest

private theorem pushFeature_up_23_pair (a b x : FeatureElem (Fin 4))
    (ha : a.range = ⟨2, 3, by decide⟩) (hb : b.range = ⟨1, 2, by decide⟩) (hx : x.range = ⟨2, 3, by decide⟩) :
    ∃ a', pushFeature .up x [a, b] = [a', b] ∧ a'.range = ⟨2, 3, by decide⟩ := by
  unfold pushFeature
  have hinc1 : hasInclusion a.range x.range := by rw [ha, hx]; decide
  rw [ite_eq_left hinc1]
  dsimp only
  unfold pushFeature
  have hmr : (mergePair .up (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
      (MergedBar.mk x.range x.penSpan x.penSpan.first x.penSpan.first)).range = ⟨2, 3, by decide⟩ := by
    simp [mergePair, ha, hx]
  have hinc2 : ¬ hasInclusion b.range (mergePair .up (MergedBar.mk a.range a.penSpan a.penSpan.first a.penSpan.first)
      (MergedBar.mk x.range x.penSpan x.penSpan.first x.penSpan.first)).range := by
    rw [hb, hmr]; decide
  rw [ite_eq_right hinc2]
  exact ⟨_, rfl, hmr⟩

private theorem foldl_pushFeature_up_23_pair (fs : List (FeatureElem (Fin 4)))
    (hall : ∀ x ∈ fs, x.range = ⟨2, 3, by decide⟩)
    (a b : FeatureElem (Fin 4))
    (ha : a.range = ⟨2, 3, by decide⟩) (hb : b.range = ⟨1, 2, by decide⟩) :
    ∃ a', fs.foldl (fun s x => pushFeature .up x s) [a, b] = [a', b] ∧ a'.range = ⟨2, 3, by decide⟩ := by
  induction fs generalizing a with
  | nil => exact ⟨a, rfl, ha⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨a1, hp1, ha1⟩ := pushFeature_up_23_pair a b x ha hb (hall x List.mem_cons_self)
    rw [hp1]
    exact ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) a1 ha1

private theorem latPens4_spec (k : Nat) :
    let h := latPens4 k
    h.IsChain penLinks ∧ (∀ d', penGeometry d' h) ∧
    (∀ p ∈ h, p.range.lo < p.range.hi) ∧
    h.length = 2 * k + 6 ∧
    fm33PenConfirmedEndingAt 0 (h.take (3 + k + 1)) 3 = [] ∧
    fm33PenConfirmedEndingAt 0 h 3 ≠ [] := by
  -- Unfold first 3 pens of latPens4 k
  have hsep0 : latStartFrac4.pivot.kind ≠ (fin4Top 2 (by decide) 4).kind ∧
      latStartFrac4.pivot.first + 3 ≤ (fin4Top 2 (by decide) 4).first :=
    ⟨by simp [latStartFrac4, fin4Bot, fin4Top, mkVertex_kind], by simp [latStartFrac4, fin4Bot, fin4Top, mkVertex_first]⟩
  let r0 : RetainedFractal (Fin 4) := ⟨fin4Top 2 (by decide) 4, some latStartFrac4.pivot, by simpa using hsep0⟩
  have hsep1 : r0.pivot.kind ≠ (fin4Bot 1 (by decide) 8).kind ∧
      r0.pivot.first + 3 ≤ (fin4Bot 1 (by decide) 8).first :=
    ⟨by simp [r0, fin4Bot, fin4Top, mkVertex_kind], by simp [r0, fin4Bot, fin4Top, mkVertex_first]⟩
  let r1 : RetainedFractal (Fin 4) := ⟨fin4Bot 1 (by decide) 8, some r0.pivot, by simpa using hsep1⟩
  have hsep2 : r1.pivot.kind ≠ (fin4Top 3 (by decide) 12).kind ∧
      r1.pivot.first + 3 ≤ (fin4Top 3 (by decide) 12).first :=
    ⟨by simp [r1, fin4Bot, fin4Top, mkVertex_kind], by simp [r1, fin4Bot, fin4Top, mkVertex_first]⟩
  let r2 : RetainedFractal (Fin 4) := ⟨fin4Top 3 (by decide) 12, some r1.pivot, by simpa using hsep2⟩
  let p0 : Pen (Fin 4) := ⟨latStartFrac4, r0, rfl⟩
  let p1 : Pen (Fin 4) := ⟨r0, r1, rfl⟩
  let p2 : Pen (Fin 4) := ⟨r1, r2, rfl⟩
  let tail := connectPivots r2 (latMidFracs4 16 k)
  have hunf : latPens4 k = p0 :: p1 :: p2 :: tail := by
    unfold latPens4 latPrefixFracs4
    simp only [List.cons_append, List.nil_append]
    rw [connectPivots_cons_of_sep latStartFrac4 _ _ hsep0,
        connectPivots_cons_of_sep r0 _ _ hsep1,
        connectPivots_cons_of_sep r1 _ _ hsep2]
  obtain ⟨hlen_t0, hch_t, hgeom_t, hpos_t, hmid_t, hlast_t⟩ :=
    latMid_props k 16 r2 (by simp [r2, fin4Top, mkVertex_kind])
      (by simp [r2, fin4Top, mkVertex_extreme]) (by simp [r2, fin4Top, mkVertex_first])
  have hlen_t : tail.length = 2 * k + 3 := hlen_t0
  have hch : (latPens4 k).IsChain penLinks := by
    rw [hunf]
    cases htl : tail with
    | nil => rw [htl] at hlen_t; simp at hlen_t
    | cons q qs =>
      have hq_st : q.start = r2 := by
        cases k with
        | zero =>
          simp only [tail, latMidFracs4] at htl
          have hs : r2.pivot.kind ≠ (fin4Bot 2 (by decide) 16).kind ∧
              r2.pivot.first + 3 ≤ (fin4Bot 2 (by decide) 16).first :=
            ⟨by simp [r2, fin4Bot, fin4Top, mkVertex_kind], by simp [r2, fin4Bot, fin4Top, mkVertex_first]⟩
          rw [connectPivots_cons_of_sep r2 _ _ hs] at htl
          exact congrArg Pen.start (List.cons.inj htl).1.symm
        | succ k' =>
          simp only [tail, latMidFracs4] at htl
          have hs : r2.pivot.kind ≠ (fin4Bot 2 (by decide) 16).kind ∧
              r2.pivot.first + 3 ≤ (fin4Bot 2 (by decide) 16).first :=
            ⟨by simp [r2, fin4Bot, fin4Top, mkVertex_kind], by simp [r2, fin4Bot, fin4Top, mkVertex_first]⟩
          rw [connectPivots_cons_of_sep r2 _ _ hs] at htl
          exact congrArg Pen.start (List.cons.inj htl).1.symm
      have hch_t' : (q :: qs).IsChain penLinks := htl ▸ hch_t
      exact List.isChain_cons_cons.mpr ⟨rfl, List.isChain_cons_cons.mpr ⟨rfl,
        List.isChain_cons_cons.mpr ⟨by simp [penLinks, p2, hq_st], hch_t'⟩⟩⟩
  have hgeom : ∀ d', penGeometry d' (latPens4 k) := by
    intro d' q hq hdir
    rw [hunf] at hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    · have hd : p0.dir = .up := by simp [Pen.dir, p0, latStartFrac4, fin4Bot, mkVertex_kind]
      cases d'
      · exact absurd hd hdir
      · simp [penFits, penNear, penFar, Pen.range, p0, latStartFrac4, r0, fin4Bot, fin4Top, mkVertex_extreme]
    · have hd : p1.dir = .down := by simp [Pen.dir, p1, r0, fin4Top, mkVertex_kind]
      cases d'
      · simp [penFits, penNear, penFar, Pen.range, p1, r0, r1, fin4Bot, fin4Top, mkVertex_extreme]
      · exact absurd hd hdir
    · have hd : p2.dir = .up := by simp [Pen.dir, p2, r1, fin4Bot, mkVertex_kind]
      cases d'
      · exact absurd hd hdir
      · simp [penFits, penNear, penFar, Pen.range, p2, r1, r2, fin4Bot, fin4Top, mkVertex_extreme]
    · exact hgeom_t d' q hq hdir
  have hpos : ∀ p ∈ latPens4 k, p.range.lo < p.range.hi := by
    intro q hq
    rw [hunf] at hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    · simp [Pen.range, p0, latStartFrac4, r0, fin4Bot, fin4Top, mkVertex_extreme]
    · simp [Pen.range, p1, r0, r1, fin4Bot, fin4Top, mkVertex_extreme]
    · simp [Pen.range, p2, r1, r2, fin4Bot, fin4Top, mkVertex_extreme]
    · exact hpos_t q hq
  have hlen : (latPens4 k).length = 2 * k + 6 := by rw [hunf]; simp [hlen_t]
  -- Helper: any prefix of tail of length ≤ 2*k+2 has only 3→2 and 2→3 pens
  have htail_mid : ∀ m (hm : m ≤ 2 * k + 2) p, p ∈ tail.take m →
      (p.dir = .up ∧ p.start.pivot.extreme = 2 ∧ p.stop.pivot.extreme = 3 ∧ p.range = ⟨2, 3, by decide⟩) ∨
      (p.dir = .down ∧ p.start.pivot.extreme = 3 ∧ p.stop.pivot.extreme = 2 ∧ p.range = ⟨2, 3, by decide⟩) := by
    intro m hm p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_take]
    simp only [List.length_take] at hj
    have hj' : j < 2 * k + 2 := by omega
    have hmj := hmid_t j (by omega) hj'
    by_cases hev : j % 2 = 0
    · right; simpa [hev] using hmj
    · left; simpa [hev] using hmj
  -- Key lemma: segmentBreak .main .up fails for ALL odd n ≥ 5 on any prefix of latPens4 k
  have hbrk_ge5 : ∀ m n, n ≥ 5 → n % 2 = 1 →
      segmentBreak .main .up (((latPens4 k).take m).take n) (((latPens4 k).take m).drop n) = none := by
    intro m n hn hodd
    unfold segmentBreak
    cases h1 : (stdFeatureSeq .up (featureSeq .up (((latPens4 k).take m).take n))).getLast? with
    | none => rfl
    | some l =>
      cases h2 : ((latPens4 k).take m).drop n with
      | nil => rfl
      | cons f r1' =>
        cases r1' with
        | nil => rfl
        | cons s r2' =>
          cases r2' with
          | nil => rfl
          | cons t r3' =>
            dsimp only
            have hdr_len : (((latPens4 k).take m).drop n).length = min m (2 * k + 6) - n := by
              simp [hlen]
            rw [h2] at hdr_len
            have hn_bd : n + 3 ≤ min m (2 * k + 6) := by simp at hdr_len; omega
            have hf_eq : f = tail[n - 3]'(by omega) := by
              have hget : (((latPens4 k).take m).drop n)[0]? = some f := by rw [h2]; rfl
              rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), hunf] at hget
              have hn3 : n = (n - 3) + 3 := by omega
              rw [hn3] at hget
              simp only [List.getElem?_cons_succ] at hget
              rw [List.getElem?_eq_getElem (by omega)] at hget
              exact (Option.some.inj hget).symm
            have hf_props := hmid_t (n - 3) (by omega) (by omega)
            have hfev : (n - 3) % 2 = 0 := by omega
            simp only [hfev, ite_true] at hf_props
            have htk_eq : ((latPens4 k).take m).take n = p0 :: p1 :: p2 :: tail.take (n - 3) := by
              rw [List.take_take, show min n m = n by omega, hunf]
              obtain ⟨d, hd⟩ : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
              rw [hd]; simp [show d + 3 - 3 = d by omega]
            have hp0d : p0.dir = .up := by simp [Pen.dir, p0, latStartFrac4, fin4Bot, mkVertex_kind]
            have hp1d : p1.dir = .down := by simp [Pen.dir, p1, r0, fin4Top, mkVertex_kind]
            have hp2d : p2.dir = .up := by simp [Pen.dir, p2, r1, fin4Bot, mkVertex_kind]
            have hfeat_unfold : featureSeq .up (p0 :: p1 :: p2 :: tail.take (n - 3)) =
                ⟨p1.range, ⟨1, 1, Nat.le_refl _⟩⟩ :: featureSeq .up (tail.take (n - 3)) 3 := by
              simp [featureSeq, List.zipIdx_cons, hp0d, hp1d, hp2d]
            have hgo_mem : ∀ (idx : Nat) (l' : List (Pen (Fin 4))),
                (∀ q ∈ l', (q.dir = .up ∧ q.start.pivot.extreme = 2 ∧ q.stop.pivot.extreme = 3 ∧ q.range = ⟨2, 3, by decide⟩) ∨
                  (q.dir = .down ∧ q.start.pivot.extreme = 3 ∧ q.stop.pivot.extreme = 2 ∧ q.range = ⟨2, 3, by decide⟩)) →
                ∀ x ∈ featureSeq .up l' idx, x.range = ⟨2, 3, by decide⟩ := by
              intro idx l' hl' x hx
              simp only [featureSeq, List.mem_filterMap] at hx
              rcases hx with ⟨⟨q, j⟩, hmem_z, hfx⟩
              have hq_mem : q ∈ l' := by
                have hgo : ∀ (xs : List (Pen (Fin 4))) (k0 : Nat), (q, j) ∈ xs.zipIdx k0 → q ∈ xs := by
                  intro xs
                  induction xs with
                  | nil => intro _ hm; simp at hm
                  | cons y ys ihy =>
                    intro k0 hm
                    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at hm
                    rcases hm with ⟨rfl, _⟩ | hm
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (ihy (k0 + 1) hm)
                exact hgo l' idx hmem_z
              rcases hl' q hq_mem with ⟨hd, _, _, _⟩ | ⟨hd, _, _, hr⟩
              · simp [hd] at hfx
              · simp [hd] at hfx; rw [← hfx]; exact hr
            have hgo_cons : ∃ x0 xs, featureSeq .up (tail.take (n - 3)) 3 = x0 :: xs ∧
                x0.range = ⟨2, 3, by decide⟩ ∧ ∀ y ∈ xs, y.range = ⟨2, 3, by decide⟩ := by
              have hlen_tk : 1 ≤ (tail.take (n - 3)).length := by simp [hlen_t]; omega
              cases htk' : tail.take (n - 3) with
              | nil => rw [htk'] at hlen_tk; simp at hlen_tk
              | cons q qs =>
                have hq0 : q = tail[0]'(by omega) := by
                  have := congrArg (·[0]?) htk'
                  rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at this
                  exact (Option.some.inj this).symm
                have hqp : q.dir = .down ∧ q.range = ⟨2, 3, by decide⟩ := by
                  rw [hq0]
                  have hm0 := hmid_t 0 (by omega) (by omega)
                  simp only [Nat.zero_mod, ite_true] at hm0
                  exact ⟨hm0.1, hm0.2.2.2⟩
                have hfs : featureSeq .up (q :: qs) 3 = ⟨q.range, ⟨3, 3, Nat.le_refl _⟩⟩ :: featureSeq .up qs 4 := by
                  simp [featureSeq, List.zipIdx_cons, hqp.1]
                refine ⟨⟨q.range, ⟨3, 3, Nat.le_refl _⟩⟩, featureSeq .up qs 4, hfs, hqp.2, ?_⟩
                exact hgo_mem 4 qs (fun u hu => htail_mid (n - 3) (by omega) u (by rw [htk']; exact List.mem_cons_of_mem _ hu))
            obtain ⟨x0, xs, hfs_eq, hx0_rng, hxs_rng⟩ := hgo_cons
            have hl_hi : l.range.hi = 3 := by
              rw [htk_eq, hfeat_unfold, hfs_eq] at h1
              unfold stdFeatureSeq at h1
              dsimp only at h1
              simp only [List.foldl_cons] at h1
              have hp1_rng : p1.range = ⟨1, 2, by decide⟩ := by
                simp [Pen.range, p1, r0, r1, fin4Bot, fin4Top, mkVertex_extreme]
              have hst1 : pushFeature .up ⟨p1.range, ⟨1, 1, Nat.le_refl _⟩⟩ [] = [⟨p1.range, ⟨1, 1, Nat.le_refl _⟩⟩] := rfl
              have hst2 : pushFeature .up x0 [⟨p1.range, ⟨1, 1, Nat.le_refl _⟩⟩] = [x0, ⟨p1.range, ⟨1, 1, Nat.le_refl _⟩⟩] := by
                unfold pushFeature
                have hni : ¬ hasInclusion p1.range x0.range := by rw [hp1_rng, hx0_rng]; decide
                rw [ite_eq_right hni]
              rw [hst1, hst2] at h1
              obtain ⟨a', hfold, ha'⟩ := foldl_pushFeature_up_23_pair xs hxs_rng x0 ⟨p1.range, ⟨1, 1, Nat.le_refl _⟩⟩ hx0_rng hp1_rng
              rw [hfold] at h1
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at h1
              rw [← h1, ha']
            have hf_st : f.start.pivot.extreme = 3 := hf_eq ▸ hf_props.2.1
            simp only [hl_hi, hf_st, advances, ite_true, lt_self_iff_false, decide_false, Bool.not_false]
            split_ifs <;> rfl
  -- Key lemma: atTimeMain ((latPens4 k).take m) = none for all m < 2*k+6
  have hat_proper : ∀ m, m < 2 * k + 6 → atTimeMain ((latPens4 k).take m) = none := by
    intro m hm
    by_cases hm6 : m < 6
    · exact atTimeMain_none_of_length_lt_six (by simp [hlen]; omega)
    · have hp0d : p0.dir = .up := by simp [Pen.dir, p0, latStartFrac4, fin4Bot, mkVertex_kind]
      have htk_cons : (latPens4 k).take m = p0 :: (p1 :: p2 :: tail).take (m - 1) := by
        rw [hunf]; cases m with | zero => omega | succ m' => rfl
      unfold atTimeMain
      rw [htk_cons]
      dsimp only
      rw [List.findSome?_eq_none_iff]
      intro n hn
      simp only [List.mem_map, List.mem_range] at hn
      rcases hn with ⟨q, hq, rfl⟩
      rw [← htk_cons, hp0d]
      cases q with
      | zero =>
        have hbrk3 : segmentBreak .main .up (((latPens4 k).take m).take 3) (((latPens4 k).take m).drop 3) = none := by
          have htk3 : ((latPens4 k).take m).take 3 = [p0, p1, p2] := by
            rw [List.take_take, show min 3 m = 3 by omega, hunf]; rfl
          have hdr3 : ((latPens4 k).take m).drop 3 = tail.take (m - 3) := by
            rw [List.drop_take, hunf]; rfl
          rw [htk3, hdr3]
          unfold segmentBreak
          have hstd3 : (stdFeatureSeq .up (featureSeq .up [p0, p1, p2])).getLast? =
              some ⟨p1.range, ⟨1, 1, Nat.le_refl _⟩⟩ := by
            have hp1d : p1.dir = .down := by simp [Pen.dir, p1, r0, fin4Top, mkVertex_kind]
            have hp2d : p2.dir = .up := by simp [Pen.dir, p2, r1, fin4Bot, mkVertex_kind]
            simp [featureSeq, List.zipIdx_cons, hp0d, hp1d, hp2d, stdFeatureSeq, pushFeature]
          rw [hstd3]
          cases hdr_eq : tail.take (m - 3) with
          | nil => rfl
          | cons f r1' =>
            cases r1' with
            | nil => rfl
            | cons s r2' =>
              cases r2' with
              | nil => rfl
              | cons t r3' =>
                dsimp only
                have hmem_all := htail_mid (m - 3) (by omega)
                rw [hdr_eq] at hmem_all
                have hf_eq : f = tail[0]'(by omega) := by
                  have := congrArg (·[0]?) hdr_eq
                  rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at this
                  exact (Option.some.inj this).symm
                have hf_p : f.dir = .down ∧ f.start.pivot.extreme = 3 ∧ f.stop.pivot.extreme = 2 ∧ f.range = ⟨2, 3, by decide⟩ := by
                  rw [hf_eq]; simpa using hmid_t 0 (by omega) (by omega)
                have hs_eq : s = tail[1]'(by omega) := by
                  have := congrArg (·[1]?) hdr_eq
                  rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at this
                  exact (Option.some.inj this).symm
                have hs_p : s.dir = .up ∧ s.start.pivot.extreme = 2 ∧ s.stop.pivot.extreme = 3 ∧ s.range = ⟨2, 3, by decide⟩ := by
                  rw [hs_eq]; simpa using hmid_t 1 (by omega) (by omega)
                have ht_eq : t = tail[2]'(by omega) := by
                  have := congrArg (·[2]?) hdr_eq
                  have hlt2 : 2 < m - 3 := by
                    have := congrArg List.length hdr_eq; simp [hlen_t] at this; omega
                  rw [List.getElem?_take_of_lt hlt2, List.getElem?_eq_getElem (by omega)] at this
                  exact (Option.some.inj this).symm
                have ht_p : t.dir = .down ∧ t.start.pivot.extreme = 3 ∧ t.stop.pivot.extreme = 2 ∧ t.range = ⟨2, 3, by decide⟩ := by
                  rw [ht_eq]; simpa using hmid_t 2 (by omega) (by omega)
                have hp1_rng : p1.range = ⟨1, 2, by decide⟩ := by
                  simp [Pen.range, p1, r0, r1, fin4Bot, fin4Top, mkVertex_extreme]
                have hov : overlapsList f.range [s.range, t.range] := by
                  rw [hf_p.2.2.2, hs_p.2.2.2, ht_p.2.2.2]; decide
                have hgap : ¬ hasFeatureGap ⟨⟨1, 2, by decide⟩, ⟨1, 1, Nat.le_refl _⟩⟩ ⟨⟨2, 3, by decide⟩, ⟨3, 3, Nat.le_refl _⟩⟩ := by
                  decide
                have hgap' : ¬ hasFeatureGap ⟨⟨1, 2, by decide⟩, ⟨1, 1, Nat.le_refl _⟩⟩ ⟨f.range, ⟨3, 3, Nat.le_refl _⟩⟩ := by
                  rw [hf_p.2.2.2]; exact hgap
                have h23 : decide ((2 : Fin 4) < 3) = true := by decide
                simp only [hf_p.1, hs_p.1, ht_p.1, hf_p.2.1, hf_p.2.2.1, hp1_rng, hov,
                  advances, h23, decide_true, decide_false, Bool.false_or, Bool.not_true,
                  Bool.false_eq_true, ite_true, ite_false, ne_eq, not_true_eq_false, reduceCtorEq]
                rw [show ([p0, p1, p2] : List (Pen (Fin 4))).length = 3 from rfl, ite_eq_right hgap']
                exact observeBreakMain_lat_mid 4 ⟨f.range, ⟨3, 3, Nat.le_refl _⟩⟩ hf_p.2.2.2 [] false (s :: t :: r3')
                  (fun q hq => hmem_all q (List.mem_cons_of_mem _ hq))
        simp [hbrk3]
      | succ q' =>
        rw [hbrk_ge5 m (3 + 2 * (q' + 1)) (by omega) (by omega)]
  -- Part 1: confirmed ending at 3 on prefix of length 3 + k + 1 is []
  have hpre_empty : fm33PenConfirmedEndingAt 0 ((latPens4 k).take (3 + k + 1)) 3 = [] := by
    unfold fm33PenConfirmedEndingAt segmentTrace
    simp only [ite_true, List.drop_zero]
    have hnone : (((latPens4 k).take (3 + k + 1)).inits.findSome? atTimeMain) = none := by
      rw [List.findSome?_eq_none_iff]
      intro pref hpref
      obtain ⟨j, _, rfl⟩ := mem_inits_exists_take hpref
      rw [List.take_take]
      have hlt : min j (3 + k + 1) < 2 * k + 6 := by omega
      exact hat_proper _ hlt
    cases hfl : ((latPens4 k).take (3 + k + 1)).length with
    | zero => rfl
    | succ fl =>
      unfold segmentTrace.walkMain
      rw [hnone]
      dsimp only
      split
      · rfl
      · rename_i n _
        simp only [Nat.zero_add, Nat.sub_zero, List.drop_zero]
        cases hsg : segmentOfPens 0 none (((latPens4 k).take (3 + k + 1)).take n) with
        | none => simp
        | some sg =>
          have hsg_none := (segmentOfPens_some_props hsg).2.1
          simp [hsg_none]
  -- Part 2: confirmed ending at 3 on full latPens4 k is non-empty!
  have hfull_ne : fm33PenConfirmedEndingAt 0 (latPens4 k) 3 ≠ [] := by
    have hp0d : p0.dir = .up := by simp [Pen.dir, p0, latStartFrac4, fin4Bot, mkVertex_kind]
    have hseg0 : ∃ s0, segmentOfPens 0 (some .noGap) [p0, p1, p2] = some s0 ∧
        s0.firstPen = 0 ∧ s0.more = [] ∧ s0.endedBy = some .noGap := by
      have hp0_rng : p0.range = ⟨0, 2, by decide⟩ := by
        simp [Pen.range, p0, latStartFrac4, r0, fin4Bot, fin4Top, mkVertex_extreme]
      have hp1_rng : p1.range = ⟨1, 2, by decide⟩ := by
        simp [Pen.range, p1, r0, r1, fin4Bot, fin4Top, mkVertex_extreme]
      have hp2_rng : p2.range = ⟨1, 3, by decide⟩ := by
        simp [Pen.range, p2, r1, r2, fin4Bot, fin4Top, mkVertex_extreme]
      have hcnd : overlapsList p0.range [p1.range, p2.range] ∧ ([] : List (Pen (Fin 4))).length % 2 = 0 ∧
          [p0, p1, p2].IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
          advances p0.dir p0.start.pivot.extreme ([p2].getLast (by simp)).stop.pivot.extreme = true := by
        refine ⟨by rw [hp0_rng, hp1_rng, hp2_rng]; decide, rfl, ?_, ?_⟩
        · have hch3 : [p0, p1, p2].IsChain penLinks := by
            have := hch.take 3; rw [hunf] at this; exact this
          exact isChain_penLinks_iff_dir_link.mp hch3
        · have hst0 : p0.start.pivot.extreme = 0 := by simp [p0, latStartFrac4, fin4Bot, mkVertex_extreme]
          have hsp2 : ([p2].getLast (by simp)).stop.pivot.extreme = 3 := by simp [p2, r2, fin4Top, mkVertex_extreme]
          rw [hp0d, hst0, hsp2]; decide
      unfold segmentOfPens
      dsimp only
      rw [dite_eq_left hcnd]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    obtain ⟨s0, hs0_eq, hs0_fp, hs0_mo, hs0_end⟩ := hseg0
    have hbrk3_full : segmentBreak .main .up [p0, p1, p2] tail = some .noGap := by
      unfold segmentBreak
      have hstd3 : (stdFeatureSeq .up (featureSeq .up [p0, p1, p2])).getLast? =
          some ⟨p1.range, ⟨1, 1, Nat.le_refl _⟩⟩ := by
        have hp1d : p1.dir = .down := by simp [Pen.dir, p1, r0, fin4Top, mkVertex_kind]
        have hp2d : p2.dir = .up := by simp [Pen.dir, p2, r1, fin4Bot, mkVertex_kind]
        simp [featureSeq, List.zipIdx_cons, hp0d, hp1d, hp2d, stdFeatureSeq, pushFeature]
      rw [hstd3]
      have hlt_last : 2 * k + 2 < tail.length := by omega
      have hsplit : tail = tail.take (2 * k + 2) ++ [tail[2 * k + 2]'hlt_last] := by
        have h1 : tail = tail.take (2 * k + 2) ++ tail.drop (2 * k + 2) := (List.take_append_drop _ _).symm
        have h2 : tail.drop (2 * k + 2) = [tail[2 * k + 2]'hlt_last] := by
          have hl : (tail.drop (2 * k + 2)).length = 1 := by simp [hlen_t]
          cases hdr : tail.drop (2 * k + 2) with
          | nil => rw [hdr] at hl; simp at hl
          | cons z zs =>
            cases zs with
            | cons _ _ => rw [hdr] at hl; simp at hl
            | nil =>
              have hz : z = tail[2 * k + 2]'hlt_last := by
                have := congrArg (·[0]?) hdr
                rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt_last] at this
                exact (Option.some.inj this).symm
              rw [hz]
        exact h1.trans (congrArg (tail.take (2 * k + 2) ++ ·) h2)
      cases htl : tail with
      | nil => rw [htl] at hlen_t; simp at hlen_t
      | cons f r1' =>
        cases r1' with
        | nil => rw [htl] at hlen_t; simp at hlen_t
        | cons s r2' =>
          cases r2' with
          | nil => rw [htl] at hlen_t; simp at hlen_t
          | cons t r3' =>
            dsimp only
            have hf_eq : f = tail[0]'(by omega) := by
              have := congrArg (·[0]?) htl; rw [List.getElem?_eq_getElem (by omega)] at this
              exact (Option.some.inj this).symm
            have hs_eq : s = tail[1]'(by omega) := by
              have := congrArg (·[1]?) htl; rw [List.getElem?_eq_getElem (by omega)] at this
              exact (Option.some.inj this).symm
            have hf_p : f.dir = .down ∧ f.start.pivot.extreme = 3 ∧ f.stop.pivot.extreme = 2 ∧ f.range = ⟨2, 3, by decide⟩ := by
              rw [hf_eq]; simpa using hmid_t 0 (by omega) (by omega)
            have hs_p : s.dir = .up ∧ s.start.pivot.extreme = 2 ∧ s.stop.pivot.extreme = 3 ∧ s.range = ⟨2, 3, by decide⟩ := by
              rw [hs_eq]; simpa using hmid_t 1 (by omega) (by omega)
            have ht_p : t.dir = .down ∧ (t.range = ⟨2, 3, by decide⟩ ∨ t.range = ⟨1, 3, by decide⟩) := by
              have ht_eq : t = tail[2]'(by omega) := by
                have := congrArg (·[2]?) htl; rw [List.getElem?_eq_getElem (by omega)] at this
                exact (Option.some.inj this).symm
              rw [ht_eq]
              cases k with
              | zero =>
                have hlt0 := hlast_t hlt_last
                exact ⟨hlt0.1, Or.inr hlt0.2.2.2⟩
              | succ k' =>
                have h2p : (tail[2]'(by omega)).dir = .down ∧ (tail[2]'(by omega)).start.pivot.extreme = 3 ∧
                    (tail[2]'(by omega)).stop.pivot.extreme = 2 ∧ (tail[2]'(by omega)).range = ⟨2, 3, by decide⟩ := by
                  simpa using hmid_t 2 (by omega) (by omega)
                exact ⟨h2p.1, Or.inl h2p.2.2.2⟩
            have hp1_rng : p1.range = ⟨1, 2, by decide⟩ := by
              simp [Pen.range, p1, r0, r1, fin4Bot, fin4Top, mkVertex_extreme]
            have hov : overlapsList f.range [s.range, t.range] := by
              rcases ht_p.2 with hr | hr <;> rw [hf_p.2.2.2, hs_p.2.2.2, hr] <;> decide
            have hgap : ¬ hasFeatureGap ⟨⟨1, 2, by decide⟩, ⟨1, 1, Nat.le_refl _⟩⟩ ⟨⟨2, 3, by decide⟩, ⟨3, 3, Nat.le_refl _⟩⟩ := by
              decide
            have hgap' : ¬ hasFeatureGap ⟨⟨1, 2, by decide⟩, ⟨1, 1, Nat.le_refl _⟩⟩ ⟨f.range, ⟨3, 3, Nat.le_refl _⟩⟩ := by
              rw [hf_p.2.2.2]; exact hgap
            have hrest_eq : s :: t :: r3' = (tail.take (2 * k + 2)).drop 1 ++ [tail[2 * k + 2]'hlt_last] := by
              have h1 := (congrArg List.tail htl).symm.trans (congrArg List.tail hsplit)
              simp only [List.tail_cons] at h1
              rw [List.tail_append_of_ne_nil (by intro hnil; have := congrArg List.length hnil; simp [hlen_t] at this)] at h1
              simpa [List.drop_one] using h1
            have h23 : decide ((2 : Fin 4) < 3) = true := by decide
            simp only [hf_p.1, hs_p.1, ht_p.1, hf_p.2.1, hf_p.2.2.1, hp1_rng, hov,
              advances, h23, decide_true, decide_false, Bool.false_or, Bool.not_true,
              Bool.false_eq_true, ite_true, ite_false, ne_eq, not_true_eq_false, reduceCtorEq]
            rw [show ([p0, p1, p2] : List (Pen (Fin 4))).length = 3 from rfl, ite_eq_right hgap']
            have hlast_p := hlast_t hlt_last
            have hobs := observeBreakMain_lat_hit 4
              ⟨f.range, ⟨3, 3, Nat.le_refl _⟩⟩ hf_p.2.2.2 [] false
              ((tail.take (2 * k + 2)).drop 1) (tail[2 * k + 2]'hlt_last)
              (fun q hq => htail_mid (2 * k + 2) le_rfl q (List.mem_of_mem_drop hq))
              ⟨hlast_p.1, hlast_p.2.1, hlast_p.2.2.1⟩
            rwa [← hrest_eq] at hobs
    have hat_full : ∃ k_w h_w e_w, atTimeMain (latPens4 k) = some (3, .noGap, k_w, h_w, e_w) := by
      unfold atTimeMain
      rw [hunf]
      dsimp only
      have hlen_ge : 1 ≤ ((p0 :: p1 :: p2 :: tail).length - 1) / 2 := by
        simp only [List.length_cons]; omega
      cases hrg : ((p0 :: p1 :: p2 :: tail).length - 1) / 2 with
      | zero => omega
      | succ rg' =>
        rw [List.range_succ_eq_map, List.map_cons, List.findSome?_cons]
        rw [hp0d]
        have htk3 : (p0 :: p1 :: p2 :: tail).take 3 = [p0, p1, p2] := rfl
        have hdr3 : (p0 :: p1 :: p2 :: tail).drop 3 = tail := rfl
        rw [htk3, hdr3, hbrk3_full]
        dsimp only
        rw [hs0_eq]
        cases htl : tail with
        | nil => rw [htl] at hlen_t; simp at hlen_t
        | cons f0 tl0 =>
          dsimp only
          simp only [ite_true, List.take_length]
          set j0 := markFirstAbsorb .up f0.start.pivot.extreme f0.stop.pivot.extreme f0.stop.pivot.extreme 1 0 tl0
          by_cases hj0 : j0 = 0
          · rw [ite_eq_left hj0]; exact ⟨_, _, _, rfl⟩
          · rw [ite_eq_right hj0]
            have hch_f0 : (f0 :: tl0).IsChain penLinks := htl ▸ hch_t
            have hf0_opp : f0.dir ≠ .up := by
              have hf0_eq : f0 = tail[0]'(by omega) := by
                have := congrArg (·[0]?) htl; rw [List.getElem?_eq_getElem (by omega)] at this
                exact (Option.some.inj this).symm
              have hm0 := hmid_t 0 (by omega) (by omega)
              simp only [Nat.zero_mod, ite_true] at hm0
              rw [hf0_eq, hm0.1]; decide
            have hj0_le : j0 ≤ tl0.length := by
              have hle := markFirstAbsorb_le .up f0.start.pivot.extreme f0.stop.pivot.extreme
                f0.stop.pivot.extreme 1 0 tl0 (by omega) (by omega)
              omega
            have hj0_even : j0 % 2 = 0 := by
              exact markFirstAbsorb_even .up f0.start.pivot.extreme f0.stop.pivot.extreme
                f0.stop.pivot.extreme f0 1 0 tl0 hch_f0 (by decide) (by simp [hf0_opp])
            have hlt_j0 : j0 < (f0 :: tl0).length := by simp; omega
            obtain ⟨p_j, hp_j⟩ : ∃ p_j, (f0 :: tl0)[j0]? = some p_j := ⟨(f0 :: tl0)[j0]'hlt_j0, List.getElem?_eq_getElem hlt_j0⟩
            obtain ⟨g0, hg0, _, _, _⟩ := splicePen?_some_of_even_chain hch_f0 rfl hp_j hj0_even
            rw [hp_j]
            dsimp only
            rw [hg0]
            exact ⟨_, _, _, rfl⟩
    obtain ⟨k_w, h_w, e_w, hat_eq⟩ := hat_full
    have hwin_full : (latPens4 k).inits.findSome? atTimeMain = some (3, .noGap, k_w, h_w, e_w) := by
      have hin : (latPens4 k).inits =
          (List.range (latPens4 k).length).map (fun m => (latPens4 k).take m) ++ [latPens4 k] := by
        rw [inits_eq_map_take_succ, List.range_succ, List.map_append, List.map_singleton, List.take_length]
      rw [hin, List.findSome?_append]
      have hnone_pre : ((List.range (latPens4 k).length).map (fun m => (latPens4 k).take m)).findSome? atTimeMain = none := by
        rw [List.findSome?_eq_none_iff]
        intro pref hpref
        simp only [List.mem_map, List.mem_range] at hpref
        rcases hpref with ⟨m, hm, rfl⟩
        exact hat_proper m (by omega)
      rw [hnone_pre]
      simpa using hat_eq
    unfold fm33PenConfirmedEndingAt segmentTrace
    simp only [ite_true, List.drop_zero]
    have hfl : (latPens4 k).length = (2 * k + 5) + 1 := by omega
    rw [hfl]
    unfold segmentTrace.walkMain
    rw [hwin_full]
    dsimp only
    have htk3 : ((latPens4 k).drop 0).take (3 - 0) = [p0, p1, p2] := by rw [hunf]; rfl
    rw [htk3, hs0_eq]
    simp [hs0_fp, hs0_mo, hs0_end]
  exact ⟨hch, hgeom, hpos, hlen, hpre_empty, hfull_ne⟩

end Group6

public section

/-- 主配置下「同向不同起点必汇合」的存在性否证：对任意满足 `fm33HasThreeOrdered P` 的价格类型与任意 `K`，
存在满足共端链（`IsChain penLinks`）与双向几何（`∀ d', penGeometry d' pens`）的笔列 `pens`（证明中以手给三价周期笔列族构造）及两个同向起点 `s₁`、
`s₂`，使 `segmentTrace .main pens s₁` 与 `segmentTrace .main pens s₂` 各至少产出 `K` 条已确认线段，
且两者全部已确认线段的半开右端笔下标（`firstPen + 3 + more.length`）两两不相等。 -/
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
  obtain ⟨a0, b0, c0, hab, hbc⟩ := h3
  let f : OrderEmb (Fin 3) P := embFin3 a0 b0 c0 hab hbc
  let M := K + 3
  let pens0 := wavePens3 M
  let pens := pens0.map (mapPen f)
  refine ⟨pens, 0, 6, isChain_mapPen f (wavePens3_chain M),
    fun d' => penGeometry_mapPen f d' (wavePens3_geom M d'), ?_, ?_, ?_, ?_⟩
  · have hlt0 : 0 < pens0.length := by simp [pens0, wavePens3_length]; omega
    have hlt6 : 6 < pens0.length := by simp [pens0, wavePens3_length]; omega
    refine ⟨mapPen f (pens0[0]'hlt0), mapPen f (pens0[6]'hlt6),
      by simp [pens, List.getElem?_eq_getElem hlt0],
      by simp [pens, List.getElem?_eq_getElem hlt6], ?_⟩
    have h0_up : (pens0[0]'hlt0).dir = .up := by
      have hrel := wavePens3_take_rel M 1 (by omega)
      have hget : (pens0.take 6)[0]? = some (pens0[0]'hlt0) := by
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt0]
      have hfa : ∀ {l₁ l₂ : List (Pen (Fin 3))} (h : List.Forall₂ (PenOrderRel embId) l₁ l₂)
          {x y}, l₁[0]? = some x → l₂[0]? = some y → x.dir = y.dir := by
        intro l₁ l₂ h x y h1 h2; cases h with | nil => simp at h1 | cons ha _ => simp at h1 h2; subst h1 h2; exact ha.1
      have h1 : ((wavePens3 1)[0]'(by simp [wavePens3_length])).dir = .up := by decide +kernel
      exact (hfa hrel hget (List.getElem?_eq_getElem (by simp [wavePens3_length]))).trans h1
    have h6_up : (pens0[6]'hlt6).dir = .up := by
      have hget : ((pens0.drop 6).take 6)[0]? = some (pens0[6]'hlt6) := by
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_eq_getElem hlt6]
      have hfa : ∀ {l₁ l₂ : List (Pen (Fin 3))} (h : List.Forall₂ (PenOrderRel embId) l₁ l₂)
          {x y}, l₁[0]? = some x → l₂[0]? = some y → x.dir = y.dir := by
        intro l₁ l₂ h x y h1 h2; cases h with | nil => simp at h1 | cons ha _ => simp at h1 h2; subst h1 h2; exact ha.1
      have h1 : ((wavePens3 1)[0]'(by simp [wavePens3_length])).dir = .up := by decide +kernel
      have hrel' : List.Forall₂ (PenOrderRel embId) ((pens0.drop 6).take 6) (wavePens3 1) := by
        have h1' := forall₂_take (wavePens3_drop_rel M 1 (by omega)) 6
        exact forall₂_penOrderRel_trans h1' (wavePens3_take_rel (M - 1) 1 (by omega))
      exact (hfa hrel' hget (List.getElem?_eq_getElem (by simp [wavePens3_length]))).trans h1
    rw [← (penOrderRel_mapPen f _).1, ← (penOrderRel_mapPen f _).1, h0_up, h6_up]
  · have htr := segmentTrace_orderRel f .main 0 (wavePens3_chain M) (isChain_mapPen f (wavePens3_chain M))
      (forall₂_mapPen f pens0)
    have hfilt := forall₂_filter_seg_isSome f htr
    rw [← hfilt.length_eq]
    have hspec := wavePens3_walkMain_spec M M 0 (0 + ·) pens0 pens0.length
      ⟨0, rfl⟩ (by simp) ⟨Or.inl rfl, fun _ _ => rfl⟩ (wavePens3_chain M)
      (forall₂_penOrderRel_refl pens0) le_rfl
    have htr_eq : segmentTrace .main pens0 0 = segmentTrace.walkMain (wavePens3 M) (0 + ·) pens0 pens0.length := by
      simp [segmentTrace, pens0]
    rw [htr_eq]
    have hlen_ge := hspec.1
    omega
  · have htr := segmentTrace_orderRel f .main 6 (wavePens3_chain M) (isChain_mapPen f (wavePens3_chain M))
      (forall₂_mapPen f pens0)
    have hfilt := forall₂_filter_seg_isSome f htr
    rw [← hfilt.length_eq]
    have hspec := wavePens3_walkMain_spec M (M - 1) 6 (6 + ·) (pens0.drop 6) (pens0.drop 6).length
      ⟨1, rfl⟩ (by omega) ⟨Or.inl rfl, fun _ _ => rfl⟩ ((wavePens3_chain M).drop 6)
      (wavePens3_drop_rel M 1 (by omega)) le_rfl
    have htr_eq : segmentTrace .main pens0 6 = segmentTrace.walkMain (wavePens3 M) (6 + ·) (pens0.drop 6) (pens0.drop 6).length := by
      simp [segmentTrace, pens0]
    rw [htr_eq]
    have hlen_ge := hspec.1
    omega
  · intro a ha b hb
    have htr0 := segmentTrace_orderRel f .main 0 (wavePens3_chain M) (isChain_mapPen f (wavePens3_chain M))
      (forall₂_mapPen f pens0)
    have htr6 := segmentTrace_orderRel f .main 6 (wavePens3_chain M) (isChain_mapPen f (wavePens3_chain M))
      (forall₂_mapPen f pens0)
    have hfilt_mem : ∀ {l₁ : List (Segment (Fin 3))} {l₂ : List (Segment P)},
        List.Forall₂ (SegOrderRel f) l₁ l₂ →
        ∀ x ∈ l₂.filter (fun s => s.endedBy.isSome),
          ∃ y ∈ l₁.filter (fun s => s.endedBy.isSome), SegOrderRel f y x := by
      intro l₁ l₂ h
      induction h with
      | nil => intro x hx; simp at hx
      | cons hs _ ih =>
        intro x hx
        simp only [List.filter_cons, hs.2.1] at hx ⊢
        split_ifs at hx ⊢
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨_, List.mem_cons_self, hs⟩
          · obtain ⟨y, hy, hrel⟩ := ih x hx
            exact ⟨y, List.mem_cons_of_mem _ hy, hrel⟩
        · exact ih x hx
    obtain ⟨a0', ha0', hrel_a⟩ := hfilt_mem htr0 a ha
    obtain ⟨b0', hb0', hrel_b⟩ := hfilt_mem htr6 b hb
    have hspec0 := wavePens3_walkMain_spec M M 0 (0 + ·) pens0 pens0.length
      ⟨0, rfl⟩ (by simp) ⟨Or.inl rfl, fun _ _ => rfl⟩ (wavePens3_chain M)
      (forall₂_penOrderRel_refl pens0) le_rfl
    have hspec6 := wavePens3_walkMain_spec M (M - 1) 6 (6 + ·) (pens0.drop 6) (pens0.drop 6).length
      ⟨1, rfl⟩ (by omega) ⟨Or.inl rfl, fun _ _ => rfl⟩ ((wavePens3_chain M).drop 6)
      (wavePens3_drop_rel M 1 (by omega)) le_rfl
    have hma := hspec0.2 a0' (by simpa [segmentTrace] using ha0')
    have hmb := hspec6.2 b0' (by simpa [segmentTrace] using hb0')
    have heq_a : a.firstPen + 3 + a.more.length = a0'.firstPen + 3 + a0'.more.length := by
      rw [← hrel_a.1, ← hrel_a.2.2.2.1]
    have heq_b : b.firstPen + 3 + b.more.length = b0'.firstPen + 3 + b0'.more.length := by
      rw [← hrel_b.1, ← hrel_b.2.2.2.1]
    rw [heq_a, heq_b]
    omega

/-- 笔列级主配置按段半开右端笔下标读取的确认等待无界：在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，对任意延迟 `k`，存在满足共端链、
双向几何与每笔严格正宽（`p.range.lo < p.range.hi`）的笔列历史 `h`，满足 `3 + k < h.length`，
使 `fm33PenConfirmedEndingAt 0` 在观察下标 `3` 处于前缀 `h.take (3 + k + 1)` 上返回 `[]`，而在整列 `h` 上非空。 -/
theorem fm33_pen_confirmedEndingAt_latency_unbounded (hinf : fm33HasInfiniteAsc P) (k : Nat) :
    ∃ h : History (Pen P),
      h.IsChain penLinks ∧ (∀ d', penGeometry d' h) ∧
      (∀ p ∈ h, p.range.lo < p.range.hi) ∧
      3 + k < h.length ∧
      fm33PenConfirmedEndingAt 0 (h.take (3 + k + 1)) 3 = [] ∧
      fm33PenConfirmedEndingAt 0 h 3 ≠ [] := by
  obtain ⟨g, hg⟩ := hinf
  let f : OrderEmb (Fin 4) P := embFin4 g hg
  let h0 := latPens4 k
  obtain ⟨hch0, hgeom0, hpos0, hlen0, hpre0, hfull0⟩ := latPens4_spec k
  let h := h0.map (mapPen f)
  have hch : h.IsChain penLinks := isChain_mapPen f hch0
  refine ⟨h, hch, fun d' => penGeometry_mapPen f d' (hgeom0 d'), penPos_mapPen f hpos0, ?_, ?_, ?_⟩
  · have hl : h.length = (latPens4 k).length := by simp [h, h0]
    omega
  · have htk_eq : h.take (3 + k + 1) = (h0.take (3 + k + 1)).map (mapPen f) := by
      simp [h, List.map_take]
    rw [htk_eq]
    have htr := segmentTrace_orderRel f .main 0 (hch0.take (3 + k + 1))
      (isChain_mapPen f (hch0.take (3 + k + 1))) (forall₂_mapPen f (h0.take (3 + k + 1)))
    have hfilt := forall₂_filter_seg_endAt f 3 htr
    change List.Forall₂ (SegOrderRel f)
      (fm33PenConfirmedEndingAt 0 (h0.take (3 + k + 1)) 3)
      (fm33PenConfirmedEndingAt 0 ((h0.take (3 + k + 1)).map (mapPen f)) 3) at hfilt
    rw [hpre0] at hfilt
    exact List.eq_nil_of_length_eq_zero hfilt.length_eq.symm
  · have htr := segmentTrace_orderRel f .main 0 hch0 hch (forall₂_mapPen f h0)
    have hfilt := forall₂_filter_seg_endAt f 3 htr
    change List.Forall₂ (SegOrderRel f)
      (fm33PenConfirmedEndingAt 0 h0 3)
      (fm33PenConfirmedEndingAt 0 h 3) at hfilt
    intro hempty
    rw [hempty] at hfilt
    exact hfull0 (List.eq_nil_of_length_eq_zero hfilt.length_eq)

/-- 在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，
笔列历史上主配置（起点 `0`）按已确认段半开右端笔下标（`firstPen + 3 + more.length`）定位的读数 `fm33PenConfirmedEndingAt 0`，
对任意自然数 `k` 均不满足 `DelayedCausal`。 -/
theorem fm33_pen_confirmedEndingAt_unbounded (hinf : fm33HasInfiniteAsc P) (k : Nat) :
    ¬ DelayedCausal (fm33PenConfirmedEndingAt (P := P) 0) k := by
  intro hdc
  obtain ⟨h, _, _, _, hlen, hpre, hfull⟩ := fm33_pen_confirmedEndingAt_latency_unbounded hinf k
  exact hfull (hpre ▸ (hdc h 3 hlen).symm)

end


section ZigzagPipeline

variable {P : Type u} [LinearOrder P]

private def zzPtBar (x : P) : Bar P := ⟨x, x, le_rfl⟩

private def zzPtMerged (x : P) (i : Nat) : MergedBar P :=
  MergedBar.singleton (zzPtBar x) i

private def zzPtMergedFrom (i : Nat) : List P → List (MergedBar P)
  | [] => []
  | x :: xs => zzPtMerged x i :: zzPtMergedFrom (i + 1) xs

private theorem zzPtMergedFrom_length (i : Nat) (xs : List P) :
    (zzPtMergedFrom i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [zzPtMergedFrom, ih]

private theorem zzPtMergedFrom_append (i : Nat) (u v : List P) :
    zzPtMergedFrom i (u ++ v) = zzPtMergedFrom i u ++ zzPtMergedFrom (i + u.length) v := by
  induction u generalizing i with
  | nil => simp [zzPtMergedFrom]
  | cons a tl ih =>
    simp only [List.cons_append, zzPtMergedFrom, List.length_cons, ih (i + 1)]
    rw [show i + 1 + tl.length = i + (tl.length + 1) by omega]

private theorem zzPtMergedFrom_drop (i n : Nat) (xs : List P) :
    (zzPtMergedFrom i xs).drop n = zzPtMergedFrom (i + n) (xs.drop n) := by
  induction xs generalizing i n with
  | nil => simp [zzPtMergedFrom]
  | cons a tl ih =>
    cases n with
    | zero => simp [zzPtMergedFrom]
    | succ m =>
      simp only [zzPtMergedFrom, List.drop_succ_cons, ih (i + 1) m]
      rw [show i + 1 + m = i + (m + 1) by omega]

private theorem zzPtMergedFrom_take (i n : Nat) (xs : List P) :
    (zzPtMergedFrom i xs).take n = zzPtMergedFrom i (xs.take n) := by
  induction xs generalizing i n with
  | nil => simp [zzPtMergedFrom]
  | cons a tl ih =>
    cases n with
    | zero => simp [zzPtMergedFrom]
    | succ m => simp [zzPtMergedFrom, ih (i + 1) m]

private theorem zzPtMergedFrom_zipIdx (i : Nat) (xs : List P) :
    ((xs.map zzPtBar).zipIdx i).map (fun p => MergedBar.singleton p.1 p.2) = zzPtMergedFrom i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a tl ih => simp [zzPtMergedFrom, zzPtMerged, ih (i + 1)]

private theorem zz_not_hasInclusion_of_ne {a b : P} (hne : a ≠ b) :
    ¬ hasInclusion (zzPtBar a) (zzPtBar b) := by
  simp only [hasInclusion, Bar.contains, zzPtBar, not_or, not_and, not_le]
  constructor
  · intro h1; exact lt_of_le_of_ne h1 hne
  · intro h1; exact lt_of_le_of_ne h1 hne.symm

private theorem zzPtMergedFrom_isInclusionFree (i : Nat) (xs : List P) (h : xs.IsChain (· ≠ ·)) :
    IsInclusionFree (zzPtMergedFrom i xs) := by
  induction xs generalizing i with
  | nil => simp [zzPtMergedFrom, IsInclusionFree]
  | cons a tl ih =>
    cases tl with
    | nil => simp [zzPtMergedFrom, IsInclusionFree]
    | cons b rest =>
      simp only [List.isChain_cons_cons] at h
      simp only [zzPtMergedFrom, IsInclusionFree, List.isChain_cons_cons]
      exact ⟨zz_not_hasInclusion_of_ne h.1, ih (i + 1) h.2⟩

private theorem zz_klineNormalize_eq (policy : InitIncludePolicy) (xs : List P)
    (h : xs.IsChain (· ≠ ·)) :
    klineNormalize policy (xs.map zzPtBar) = zzPtMergedFrom 0 xs := by
  have hfree : (xs.map zzPtBar).IsChain (fun a b => ¬ hasInclusion a b) := by
    rw [List.isChain_map]
    exact h.imp fun _ _ hne => zz_not_hasInclusion_of_ne hne
  rw [Chan.Proofs.KlineBasics.klineNormalize_of_inclusionFree policy _ hfree]
  exact zzPtMergedFrom_zipIdx 0 xs

private theorem zz_classify_top {a b c : P} (hab : a < b) (hcb : c < b) :
    classifyTriple (zzPtBar a) (zzPtBar b) (zzPtBar c) = some .top := by
  simp [classifyTriple, Bar.strictUp, Bar.strictDown, zzPtBar, hab, hcb, le_of_lt hcb]

private theorem zz_classify_bottom {a b c : P} (hba : b < a) (hbc : b < c) :
    classifyTriple (zzPtBar a) (zzPtBar b) (zzPtBar c) = some .bottom := by
  have h1 : ¬ (a < b) := not_lt_of_gt hba
  simp [classifyTriple, Bar.strictUp, Bar.strictDown, zzPtBar, h1, hba, hbc, le_of_lt hbc]

private theorem zz_classify_rising {a b c : P} (hab : a < b) (hbc : b < c) :
    classifyTriple (zzPtBar a) (zzPtBar b) (zzPtBar c) = some .rising := by
  simp [classifyTriple, Bar.strictUp, zzPtBar, hab, hbc]

private theorem zz_classify_falling {a b c : P} (hba : b < a) (hcb : c < b) :
    classifyTriple (zzPtBar a) (zzPtBar b) (zzPtBar c) = some .falling := by
  have h1 : ¬ (a < b) := not_lt_of_gt hba
  simp [classifyTriple, Bar.strictUp, Bar.strictDown, zzPtBar, h1, hba, hcb]

private theorem zz_scan_step_top (i : Nat) (a b c : P) (rest : List P)
    (hab : a < b) (hcb : c < b) :
    scanFractalsFrom i (zzPtMergedFrom i (a :: b :: c :: rest)) =
      ⟨i, zzPtMerged a i, zzPtMerged b (i + 1), zzPtMerged c (i + 2),
        .top, zz_classify_top hab hcb⟩ ::
      scanFractalsFrom (i + 1) (zzPtMergedFrom (i + 1) (b :: c :: rest)) := by
  simp only [zzPtMergedFrom]
  rw [scanFractalsFrom]
  have hcl : classifyTriple (zzPtMerged a i).range (zzPtMerged b (i + 1)).range
      (zzPtMerged c (i + 1 + 1)).range = some .top := zz_classify_top hab hcb
  split <;> simp_all [Nat.add_assoc]

private theorem zz_scan_step_bottom (i : Nat) (a b c : P) (rest : List P)
    (hba : b < a) (hbc : b < c) :
    scanFractalsFrom i (zzPtMergedFrom i (a :: b :: c :: rest)) =
      ⟨i, zzPtMerged a i, zzPtMerged b (i + 1), zzPtMerged c (i + 2),
        .bottom, zz_classify_bottom hba hbc⟩ ::
      scanFractalsFrom (i + 1) (zzPtMergedFrom (i + 1) (b :: c :: rest)) := by
  simp only [zzPtMergedFrom]
  rw [scanFractalsFrom]
  have hcl : classifyTriple (zzPtMerged a i).range (zzPtMerged b (i + 1)).range
      (zzPtMerged c (i + 1 + 1)).range = some .bottom := zz_classify_bottom hba hbc
  split <;> simp_all [Nat.add_assoc]

private theorem zz_scan_step_skip_up (i : Nat) (a b c : P) (rest : List P)
    (hab : a < b) (hbc : b < c) :
    scanFractalsFrom i (zzPtMergedFrom i (a :: b :: c :: rest)) =
      scanFractalsFrom (i + 1) (zzPtMergedFrom (i + 1) (b :: c :: rest)) := by
  simp only [zzPtMergedFrom]
  rw [scanFractalsFrom]
  have hcl : classifyTriple (zzPtMerged a i).range (zzPtMerged b (i + 1)).range
      (zzPtMerged c (i + 1 + 1)).range = some .rising := zz_classify_rising hab hbc
  split <;> simp_all

private theorem zz_scan_step_skip_down (i : Nat) (a b c : P) (rest : List P)
    (hba : b < a) (hcb : c < b) :
    scanFractalsFrom i (zzPtMergedFrom i (a :: b :: c :: rest)) =
      scanFractalsFrom (i + 1) (zzPtMergedFrom (i + 1) (b :: c :: rest)) := by
  simp only [zzPtMergedFrom]
  rw [scanFractalsFrom]
  have hcl : classifyTriple (zzPtMerged a i).range (zzPtMerged b (i + 1)).range
      (zzPtMerged c (i + 1 + 1)).range = some .falling := zz_classify_falling hba hcb
  split <;> simp_all

omit [LinearOrder P] in
private theorem zz_getLast_rel_of_chain {R : P → P → Prop} {l : List P} {x : P}
    (hl : l ≠ []) (hc : (l ++ [x]).IsChain R) : R (l.getLast hl) x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih =>
    cases tl with
    | nil => simpa using hc
    | cons b tl2 =>
      simp only [List.cons_append, List.isChain_cons_cons] at hc
      simpa [List.getLast_cons (List.cons_ne_nil _ _)] using ih (List.cons_ne_nil _ _) hc.2

private theorem zz_scan_strictUp_turn (i : Nat) (u : List P) (hu : u ≠ []) (x y : P) (rest : List P)
    (hinc : (u ++ [x]).IsChain (· < ·)) (hdown : y < x) :
    scanFractalsFrom i (zzPtMergedFrom i (u ++ x :: y :: rest)) =
      ⟨i + u.length - 1,
        zzPtMerged (u.getLast hu) (i + u.length - 1),
        zzPtMerged x (i + u.length),
        zzPtMerged y (i + u.length + 1),
        .top, zz_classify_top (zz_getLast_rel_of_chain hu hinc) hdown⟩ ::
      scanFractalsFrom (i + u.length) (zzPtMergedFrom (i + u.length) (x :: y :: rest)) := by
  induction u generalizing i with
  | nil => exact absurd rfl hu
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.singleton_append, List.length_singleton, Nat.add_sub_cancel,
        List.getLast_singleton]
      simp only [List.singleton_append, List.isChain_cons_cons] at hinc
      exact zz_scan_step_top i a x y rest hinc.1 hdown
    | cons b tl2 =>
      simp only [List.cons_append, List.isChain_cons_cons] at hinc
      have hstep :
          scanFractalsFrom i (zzPtMergedFrom i (a :: b :: (tl2 ++ x :: y :: rest))) =
            scanFractalsFrom (i + 1) (zzPtMergedFrom (i + 1) (b :: (tl2 ++ x :: y :: rest))) := by
        cases tl2 with
        | nil =>
          simp only [List.nil_append, List.isChain_cons_cons] at hinc ⊢
          exact zz_scan_step_skip_up i a b x (y :: rest) hinc.1 hinc.2.1
        | cons c tl3 =>
          simp only [List.cons_append, List.isChain_cons_cons] at hinc
          exact zz_scan_step_skip_up i a b c (tl3 ++ x :: y :: rest) hinc.1 hinc.2.1
      rw [List.cons_append, List.cons_append, hstep]
      have hrec := ih (i + 1) (List.cons_ne_nil _ _) hinc.2
      rw [List.cons_append] at hrec
      rw [hrec]
      have h2 : i + 1 + (b :: tl2).length = i + (a :: b :: tl2).length := by simp; omega
      have hlast : (b :: tl2).getLast (List.cons_ne_nil _ _) = (a :: b :: tl2).getLast hu := by simp
      simp only [h2, hlast]

private theorem zz_scan_strictDown_turn (i : Nat) (u : List P) (hu : u ≠ []) (x y : P) (rest : List P)
    (hdec : (u ++ [x]).IsChain (fun a b => b < a)) (hup : x < y) :
    scanFractalsFrom i (zzPtMergedFrom i (u ++ x :: y :: rest)) =
      ⟨i + u.length - 1,
        zzPtMerged (u.getLast hu) (i + u.length - 1),
        zzPtMerged x (i + u.length),
        zzPtMerged y (i + u.length + 1),
        .bottom, zz_classify_bottom (zz_getLast_rel_of_chain hu hdec) hup⟩ ::
      scanFractalsFrom (i + u.length) (zzPtMergedFrom (i + u.length) (x :: y :: rest)) := by
  induction u generalizing i with
  | nil => exact absurd rfl hu
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.singleton_append, List.length_singleton, Nat.add_sub_cancel,
        List.getLast_singleton]
      simp only [List.singleton_append, List.isChain_cons_cons] at hdec
      exact zz_scan_step_bottom i a x y rest hdec.1 hup
    | cons b tl2 =>
      simp only [List.cons_append, List.isChain_cons_cons] at hdec
      have hstep :
          scanFractalsFrom i (zzPtMergedFrom i (a :: b :: (tl2 ++ x :: y :: rest))) =
            scanFractalsFrom (i + 1) (zzPtMergedFrom (i + 1) (b :: (tl2 ++ x :: y :: rest))) := by
        cases tl2 with
        | nil =>
          simp only [List.nil_append, List.isChain_cons_cons] at hdec ⊢
          exact zz_scan_step_skip_down i a b x (y :: rest) hdec.1 hdec.2.1
        | cons c tl3 =>
          simp only [List.cons_append, List.isChain_cons_cons] at hdec
          exact zz_scan_step_skip_down i a b c (tl3 ++ x :: y :: rest) hdec.1 hdec.2.1
      rw [List.cons_append, List.cons_append, hstep]
      have hrec := ih (i + 1) (List.cons_ne_nil _ _) hdec.2
      rw [List.cons_append] at hrec
      rw [hrec]
      have h2 : i + 1 + (b :: tl2).length = i + (a :: b :: tl2).length := by simp; omega
      have hlast : (b :: tl2).getLast (List.cons_ne_nil _ _) = (a :: b :: tl2).getLast hu := by simp
      simp only [h2, hlast]

private theorem zz_scan_strictUp_nil (i : Nat) (u : List P) (hinc : u.IsChain (· < ·)) :
    scanFractalsFrom i (zzPtMergedFrom i u) = [] := by
  induction u generalizing i with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl2 =>
      cases tl2 with
      | nil => rfl
      | cons c tl3 =>
        have h1 : a < b := (List.isChain_cons_cons.mp hinc).1
        have htail : (b :: c :: tl3).IsChain (· < ·) := (List.isChain_cons_cons.mp hinc).2
        have h2 : b < c := (List.isChain_cons_cons.mp htail).1
        rw [zz_scan_step_skip_up i a b c tl3 h1 h2]
        exact ih (i + 1) htail

private def zzLegUp (S a b : Nat) : List Nat :=
  ((List.range (S - 1)).map fun t => a * S + t) ++ [b * S - 1]

private def zzLegDown (S a b : Nat) : List Nat :=
  ((List.range (S - 1)).map fun t => a * S - t) ++ [b * S + 1]

private def zzBodyEnd (S : Nat) : Dir → List Nat → List Nat
  | _, [] => []
  | _, [v] => [v * S]
  | .up, [a, b] => zzLegUp S a b ++ [b * S, b * S - 1]
  | .down, [a, b] => zzLegDown S a b ++ [b * S, b * S + 1]
  | .up, a :: b :: c :: rest => zzLegUp S a b ++ zzBodyEnd S .down (b :: c :: rest)
  | .down, a :: b :: c :: rest => zzLegDown S a b ++ zzBodyEnd S .up (b :: c :: rest)

private def zzVals (S : Nat) (d : Dir) : List Nat → List Nat
  | a :: b :: rest => (if d = .up then a * S + 1 else a * S - 1) :: zzBodyEnd S d (a :: b :: rest)
  | _ => []

private def ValidZZ : Dir → List Nat → Prop
  | _, [] => False
  | _, [_] => False
  | .up, [a, b] => 1 ≤ a ∧ a < b
  | .down, [a, b] => 1 ≤ b ∧ b < a
  | .up, a :: b :: c :: rest => 1 ≤ a ∧ a < b ∧ ValidZZ .down (b :: c :: rest)
  | .down, a :: b :: c :: rest => 1 ≤ b ∧ b < a ∧ ValidZZ .up (b :: c :: rest)

private theorem zzLegUp_length (S a b : Nat) (hS : 4 ≤ S) : (zzLegUp S a b).length = S := by
  simp [zzLegUp]; omega

private theorem zzLegDown_length (S a b : Nat) (hS : 4 ≤ S) : (zzLegDown S a b).length = S := by
  simp [zzLegDown]; omega

private theorem zzLegUp_getLast (S a b : Nat) :
    (zzLegUp S a b).getLast (by simp [zzLegUp]) = b * S - 1 := by
  simp [zzLegUp]

private theorem zzLegDown_getLast (S a b : Nat) :
    (zzLegDown S a b).getLast (by simp [zzLegDown]) = b * S + 1 := by
  simp [zzLegDown]

private theorem zzLegUp_head2 (S a b : Nat) (hS : 4 ≤ S) :
    ∃ tl, zzLegUp S a b = a * S :: (a * S + 1) :: tl := by
  obtain ⟨k, hk⟩ : ∃ k, S - 1 = k + 2 := ⟨S - 3, by omega⟩
  unfold zzLegUp
  rw [hk]
  have hr : List.range (k + 2) = 0 :: 1 :: (List.range k).map (· + 2) := by
    rw [List.range_succ_eq_map, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def]
  rw [hr]
  refine ⟨(((List.range k).map (· + 2)).map fun t => a * S + t) ++ [b * S - 1], ?_⟩
  simp

private theorem zzLegDown_head2 (S a b : Nat) (hS : 4 ≤ S) :
    ∃ tl, zzLegDown S a b = a * S :: (a * S - 1) :: tl := by
  obtain ⟨k, hk⟩ : ∃ k, S - 1 = k + 2 := ⟨S - 3, by omega⟩
  unfold zzLegDown
  rw [hk]
  have hr : List.range (k + 2) = 0 :: 1 :: (List.range k).map (· + 2) := by
    rw [List.range_succ_eq_map, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def]
  rw [hr]
  refine ⟨(((List.range k).map (· + 2)).map fun t => a * S - t) ++ [b * S + 1], ?_⟩
  simp

private theorem zzBodyEnd_head2 (S : Nat) (hS : 4 ≤ S) (d : Dir) (a b : Nat) (rest : List Nat) :
    ∃ tl, zzBodyEnd S d (a :: b :: rest) =
      a * S :: (if d = .up then a * S + 1 else a * S - 1) :: tl := by
  cases rest with
  | nil =>
    cases d with
    | up =>
      obtain ⟨tl, htl⟩ := zzLegUp_head2 S a b hS
      exact ⟨tl ++ [b * S, b * S - 1], by simp [zzBodyEnd, htl]⟩
    | down =>
      obtain ⟨tl, htl⟩ := zzLegDown_head2 S a b hS
      exact ⟨tl ++ [b * S, b * S + 1], by simp [zzBodyEnd, htl]⟩
  | cons c rest' =>
    cases d with
    | up =>
      obtain ⟨tl, htl⟩ := zzLegUp_head2 S a b hS
      exact ⟨tl ++ zzBodyEnd S .down (b :: c :: rest'), by simp [zzBodyEnd, htl]⟩
    | down =>
      obtain ⟨tl, htl⟩ := zzLegDown_head2 S a b hS
      exact ⟨tl ++ zzBodyEnd S .up (b :: c :: rest'), by simp [zzBodyEnd, htl]⟩

private theorem isChain_range_add (m c hi : Nat) (hhi : c + m ≤ hi) :
    (((List.range m).map fun t => c + t) ++ [hi]).IsChain (· < ·) := by
  induction m generalizing c with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.cons_append]
    have h1 : (((List.range k).map fun t => c + (t + 1)) ++ [hi]) =
        (((List.range k).map fun t => (c + 1) + t) ++ [hi]) := by
      congr 1; apply List.map_congr_left; intro t _; omega
    rw [show (fun x => c + x) ∘ Nat.succ = (fun t => c + (t + 1)) from rfl, h1]
    have hrec := ih (c + 1) (by omega)
    cases k with
    | zero =>
      simp only [List.range_zero, List.map_nil, List.nil_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true]
      omega
    | succ k' =>
      rw [List.range_succ_eq_map] at hrec ⊢
      simp only [List.map_cons, List.cons_append, List.isChain_cons_cons] at hrec ⊢
      exact ⟨by omega, hrec⟩

private theorem isChain_range_sub (m c lo : Nat) (hlo : lo + m ≤ c) :
    (((List.range m).map fun t => c - t) ++ [lo]).IsChain (fun x y => y < x) := by
  induction m generalizing c with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.cons_append]
    have h1 : (((List.range k).map fun t => c - (t + 1)) ++ [lo]) =
        (((List.range k).map fun t => (c - 1) - t) ++ [lo]) := by
      congr 1; apply List.map_congr_left; intro t _; omega
    rw [show (fun x => c - x) ∘ Nat.succ = (fun t => c - (t + 1)) from rfl, h1]
    have hrec := ih (c - 1) (by omega)
    cases k with
    | zero =>
      simp only [List.range_zero, List.map_nil, List.nil_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true]
      omega
    | succ k' =>
      rw [List.range_succ_eq_map] at hrec ⊢
      simp only [List.map_cons, List.cons_append, List.isChain_cons_cons] at hrec ⊢
      exact ⟨by omega, hrec⟩

private theorem zzLegUp_chain_lt (S a b : Nat) (hS : 4 ≤ S) (hab : a < b) :
    (zzLegUp S a b ++ [b * S]).IsChain (· < ·) := by
  have h1 := isChain_range_add (S - 1) (a * S) (b * S - 1) (by
    have hmul : (a + 1) * S ≤ b * S := Nat.mul_le_mul_right S hab
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega)
  have h2 : b * S - 1 < b * S := by
    have hmul : 1 * S ≤ b * S := Nat.mul_le_mul_right S (by omega)
    omega
  unfold zzLegUp
  rw [List.append_assoc]
  have hsnoc : ∀ {l : List Nat} {x y : Nat}, (l ++ [x]).IsChain (· < ·) → x < y →
      (l ++ [x, y]).IsChain (· < ·) := by
    intro l x y hc hxy
    induction l with
    | nil => simpa using hxy
    | cons u tl ih =>
      cases tl with
      | nil =>
        simp only [List.singleton_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at hc ⊢
        exact ⟨hc, hxy⟩
      | cons v tl2 =>
        simp only [List.cons_append, List.isChain_cons_cons] at hc ⊢
        exact ⟨hc.1, ih hc.2⟩
  exact hsnoc h1 h2

private theorem zzLegDown_chain_gt (S a b : Nat) (hS : 4 ≤ S) (hba : b < a) :
    (zzLegDown S a b ++ [b * S]).IsChain (fun x y => y < x) := by
  have h1 := isChain_range_sub (S - 1) (a * S) (b * S + 1) (by
    have hmul : (b + 1) * S ≤ a * S := Nat.mul_le_mul_right S hba
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega)
  have h2 : b * S < b * S + 1 := by omega
  unfold zzLegDown
  rw [List.append_assoc]
  have hsnoc : ∀ {l : List Nat} {x y : Nat}, (l ++ [x]).IsChain (fun u v => v < u) → y < x →
      (l ++ [x, y]).IsChain (fun u v => v < u) := by
    intro l x y hc hxy
    induction l with
    | nil => simpa using hxy
    | cons u tl ih =>
      cases tl with
      | nil =>
        simp only [List.singleton_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at hc ⊢
        exact ⟨hc, hxy⟩
      | cons v tl2 =>
        simp only [List.cons_append, List.isChain_cons_cons] at hc ⊢
        exact ⟨hc.1, ih hc.2⟩
  exact hsnoc h1 h2

private theorem zzLegUp_bounds (S a b : Nat) (hS : 4 ≤ S) (hab : a < b) :
    ∀ x ∈ zzLegUp S a b, a * S ≤ x ∧ x ≤ b * S := by
  intro x hx
  have hmul : (a + 1) * S ≤ b * S := Nat.mul_le_mul_right S hab
  rw [Nat.add_mul, Nat.one_mul] at hmul
  simp only [zzLegUp, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
  rcases hx with ⟨t, ht, rfl⟩ | rfl <;> omega

private theorem zzLegDown_bounds (S a b : Nat) (hS : 4 ≤ S) (hba : b < a) :
    ∀ x ∈ zzLegDown S a b, b * S ≤ x ∧ x ≤ a * S := by
  intro x hx
  have hmul : (b + 1) * S ≤ a * S := Nat.mul_le_mul_right S hba
  rw [Nat.add_mul, Nat.one_mul] at hmul
  simp only [zzLegDown, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
  rcases hx with ⟨t, ht, rfl⟩ | rfl <;> omega

private theorem zz_isChain_append_overlap {α : Type*} {R : α → α → Prop}
    {u v : List α} {x : α} (hu : (u ++ [x]).IsChain R) (hv : (x :: v).IsChain R) :
    (u ++ x :: v).IsChain R := by
  induction u with
  | nil => simpa using hv
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.singleton_append, List.isChain_cons_cons] at hu ⊢
      exact ⟨hu.1, hv⟩
    | cons b tl2 =>
      simp only [List.cons_append, List.isChain_cons_cons] at hu ⊢
      exact ⟨hu.1, ih hu.2⟩

private theorem zzBodyEnd_adj_ne (S : Nat) (hS : 4 ≤ S) (d : Dir) (vs : List Nat)
    (hv : ValidZZ d vs) : (zzBodyEnd S d vs).IsChain (· ≠ ·) := by
  match d, vs with
  | _, [] => exact False.elim hv
  | _, [_] => exact False.elim hv
  | .up, [a, b] =>
    obtain ⟨ha, hab⟩ := hv
    have hc := (zzLegUp_chain_lt S a b hS hab).imp (fun _ _ h => Nat.ne_of_lt h)
    have hmul : 1 * S ≤ b * S := Nat.mul_le_mul_right S (by omega)
    have htail : ([b * S, b * S - 1] : List Nat).IsChain (· ≠ ·) := by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; omega
    exact zz_isChain_append_overlap hc htail
  | .down, [a, b] =>
    obtain ⟨hb, hba⟩ := hv
    have hc := (zzLegDown_chain_gt S a b hS hba).imp (fun _ _ h => Nat.ne_of_gt h)
    have htail : ([b * S, b * S + 1] : List Nat).IsChain (· ≠ ·) := by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; omega
    exact zz_isChain_append_overlap hc htail
  | .up, a :: b :: c :: rest =>
    obtain ⟨_, hab, hrest⟩ := hv
    have hc := (zzLegUp_chain_lt S a b hS hab).imp (fun _ _ h => Nat.ne_of_lt h)
    have hrec := zzBodyEnd_adj_ne S hS .down (b :: c :: rest) hrest
    obtain ⟨tl, htl⟩ := zzBodyEnd_head2 S hS .down b c rest
    simp only [zzBodyEnd, htl, reduceCtorEq, ↓reduceIte] at hrec ⊢
    exact zz_isChain_append_overlap hc hrec
  | .down, a :: b :: c :: rest =>
    obtain ⟨_, hba, hrest⟩ := hv
    have hc := (zzLegDown_chain_gt S a b hS hba).imp (fun _ _ h => Nat.ne_of_gt h)
    have hrec := zzBodyEnd_adj_ne S hS .up (b :: c :: rest) hrest
    obtain ⟨tl, htl⟩ := zzBodyEnd_head2 S hS .up b c rest
    simp only [zzBodyEnd, htl, ↓reduceIte] at hrec ⊢
    exact zz_isChain_append_overlap hc hrec

private theorem zzHeadGe1 (d : Dir) (a b : Nat) (rest : List Nat)
    (hv : ValidZZ d (a :: b :: rest)) : 1 ≤ a := by
  cases d with
  | up =>
    cases rest with
    | nil => exact hv.1
    | cons _ _ => exact hv.1
  | down =>
    cases rest with
    | nil => exact Nat.le_trans hv.1 (Nat.le_of_lt hv.2)
    | cons _ _ => exact Nat.le_trans hv.1 (Nat.le_of_lt hv.2.1)

private theorem zzVals_adj_ne (S : Nat) (hS : 4 ≤ S) (d : Dir) (vs : List Nat)
    (hv : ValidZZ d vs) : (zzVals S d vs).IsChain (· ≠ ·) := by
  match d, vs with
  | _, [] => exact False.elim hv
  | _, [_] => exact False.elim hv
  | .up, a :: b :: rest =>
    have hrec := zzBodyEnd_adj_ne S hS .up (a :: b :: rest) hv
    obtain ⟨tl, htl⟩ := zzBodyEnd_head2 S hS .up a b rest
    simp only [zzVals, ↓reduceIte, htl] at hrec ⊢
    exact List.isChain_cons_cons.mpr ⟨by omega, hrec⟩
  | .down, a :: b :: rest =>
    have ha1 : 1 ≤ a := zzHeadGe1 .down a b rest hv
    have hmul : 1 * S ≤ a * S := Nat.mul_le_mul_right S ha1
    have hrec := zzBodyEnd_adj_ne S hS .down (a :: b :: rest) hv
    obtain ⟨tl, htl⟩ := zzBodyEnd_head2 S hS .down a b rest
    simp only [zzVals, reduceCtorEq, ↓reduceIte, htl] at hrec ⊢
    exact List.isChain_cons_cons.mpr ⟨by omega, hrec⟩

private def zzMkFrac (g : Nat → P) (hg : StrictMono g) (S : Nat) (hS : 4 ≤ S)
    (i : Nat) (d : Dir) (v : Nat) (hv : 1 ≤ v) : LocalFractal P :=
  match d with
  | .up =>
    ⟨i, zzPtMerged (g (v * S + 1)) i, zzPtMerged (g (v * S)) (i + 1),
      zzPtMerged (g (v * S + 1)) (i + 2), .bottom,
      zz_classify_bottom (hg (by omega)) (hg (by omega))⟩
  | .down =>
    ⟨i, zzPtMerged (g (v * S - 1)) i, zzPtMerged (g (v * S)) (i + 1),
      zzPtMerged (g (v * S - 1)) (i + 2), .top,
      zz_classify_top (hg (by have : 1 * S ≤ v * S := Nat.mul_le_mul_right S hv; omega))
        (hg (by have : 1 * S ≤ v * S := Nat.mul_le_mul_right S hv; omega))⟩

private def zzExpectedTail (g : Nat → P) (hg : StrictMono g) (S : Nat) (hS : 4 ≤ S) :
    Nat → (d : Dir) → (vs : List Nat) → ValidZZ d vs → List (LocalFractal P)
  | _, _, [], hv => False.elim hv
  | _, _, [_], hv => False.elim hv
  | i, .up, [_, b], hv =>
    [zzMkFrac g hg S hS (i + S - 1) .down b (Nat.le_trans hv.1 (Nat.le_of_lt hv.2))]
  | i, .down, [_, b], hv =>
    [zzMkFrac g hg S hS (i + S - 1) .up b hv.1]
  | i, .up, _ :: b :: c :: rest, hv =>
    zzMkFrac g hg S hS (i + S - 1) .down b (Nat.le_trans hv.1 (Nat.le_of_lt hv.2.1)) ::
      zzExpectedTail g hg S hS (i + S) .down (b :: c :: rest) hv.2.2
  | i, .down, _ :: b :: c :: rest, hv =>
    zzMkFrac g hg S hS (i + S - 1) .up b hv.1 ::
      zzExpectedTail g hg S hS (i + S) .up (b :: c :: rest) hv.2.2

private def zzExpectedFracs (g : Nat → P) (hg : StrictMono g) (S : Nat) (hS : 4 ≤ S)
    (d : Dir) (vs : List Nat) (hv : ValidZZ d vs) : List (LocalFractal P) :=
  match vs, hv with
  | a :: b :: rest, hv =>
    zzMkFrac g hg S hS 0 d a (zzHeadGe1 d a b rest hv) ::
      zzExpectedTail g hg S hS 1 d (a :: b :: rest) hv

private theorem zz_scan_bodyEnd (g : Nat → P) (hg : StrictMono g) (S : Nat) (hS : 4 ≤ S)
    (i : Nat) (d : Dir) (vs : List Nat) (hv : ValidZZ d vs) :
    scanFractalsFrom i (zzPtMergedFrom i ((zzBodyEnd S d vs).map g)) =
      zzExpectedTail g hg S hS i d vs hv := by
  have hsub1 : i + S - 1 + 1 = i + S := by omega
  have hsub2 : i + S - 1 + 2 = i + S + 1 := by omega
  match d, vs with
  | _, [] => exact False.elim hv
  | _, [_] => exact False.elim hv
  | .up, [a, b] =>
    obtain ⟨ha, hab⟩ := hv
    have hmul : 1 * S ≤ b * S := Nat.mul_le_mul_right S (by omega)
    simp only [zzBodyEnd, List.map_append, List.map_cons, List.map_nil]
    have hinc : ((zzLegUp S a b).map g ++ [g (b * S)]).IsChain (· < ·) := by
      have hc := zzLegUp_chain_lt S a b hS hab
      rw [← List.map_singleton, ← List.map_append, List.isChain_map]
      exact hc.imp fun _ _ h => hg h
    have hsc := zz_scan_strictUp_turn i ((zzLegUp S a b).map g) (by simp [zzLegUp])
      (g (b * S)) (g (b * S - 1)) [] hinc (hg (by omega))
    rw [hsc]
    have hlen : ((zzLegUp S a b).map g).length = S := by simp [zzLegUp_length S a b hS]
    have hlast : ((zzLegUp S a b).map g).getLast (by simp [zzLegUp]) = g (b * S - 1) := by
      rw [List.getLast_map (by simp [zzLegUp]), zzLegUp_getLast]
    simp only [hlen, hlast, zzExpectedTail, zzMkFrac, zzPtMergedFrom, scanFractalsFrom, hsub1, hsub2]
  | .down, [a, b] =>
    obtain ⟨hb, hba⟩ := hv
    simp only [zzBodyEnd, List.map_append, List.map_cons, List.map_nil]
    have hdec : ((zzLegDown S a b).map g ++ [g (b * S)]).IsChain (fun x y => y < x) := by
      have hc := zzLegDown_chain_gt S a b hS hba
      rw [← List.map_singleton, ← List.map_append, List.isChain_map]
      exact hc.imp fun _ _ h => hg h
    have hsc := zz_scan_strictDown_turn i ((zzLegDown S a b).map g) (by simp [zzLegDown])
      (g (b * S)) (g (b * S + 1)) [] hdec (hg (by omega))
    rw [hsc]
    have hlen : ((zzLegDown S a b).map g).length = S := by simp [zzLegDown_length S a b hS]
    have hlast : ((zzLegDown S a b).map g).getLast (by simp [zzLegDown]) = g (b * S + 1) := by
      rw [List.getLast_map (by simp [zzLegDown]), zzLegDown_getLast]
    simp only [hlen, hlast, zzExpectedTail, zzMkFrac, zzPtMergedFrom, scanFractalsFrom, hsub1, hsub2]
  | .up, a :: b :: c :: rest =>
    obtain ⟨ha, hab, hrest⟩ := hv
    have hmul : 1 * S ≤ b * S := Nat.mul_le_mul_right S (by omega)
    obtain ⟨tl, htl⟩ := zzBodyEnd_head2 S hS .down b c rest
    simp only [zzBodyEnd, htl, reduceCtorEq, ↓reduceIte, List.map_append, List.map_cons]
    have hinc : ((zzLegUp S a b).map g ++ [g (b * S)]).IsChain (· < ·) := by
      have hc := zzLegUp_chain_lt S a b hS hab
      rw [← List.map_singleton, ← List.map_append, List.isChain_map]
      exact hc.imp fun _ _ h => hg h
    have hsc := zz_scan_strictUp_turn i ((zzLegUp S a b).map g) (by simp [zzLegUp])
      (g (b * S)) (g (b * S - 1)) (tl.map g) hinc (hg (by omega))
    rw [hsc]
    have hlen : ((zzLegUp S a b).map g).length = S := by simp [zzLegUp_length S a b hS]
    have hlast : ((zzLegUp S a b).map g).getLast (by simp [zzLegUp]) = g (b * S - 1) := by
      rw [List.getLast_map (by simp [zzLegUp]), zzLegUp_getLast]
    have hih := zz_scan_bodyEnd g hg S hS (i + S) .down (b :: c :: rest) hrest
    simp only [htl, reduceCtorEq, ↓reduceIte, List.map_cons] at hih
    simp only [hlen, hlast, hih, zzExpectedTail, zzMkFrac, hsub1, hsub2]
  | .down, a :: b :: c :: rest =>
    obtain ⟨hb, hba, hrest⟩ := hv
    obtain ⟨tl, htl⟩ := zzBodyEnd_head2 S hS .up b c rest
    simp only [zzBodyEnd, htl, ↓reduceIte, List.map_append, List.map_cons]
    have hdec : ((zzLegDown S a b).map g ++ [g (b * S)]).IsChain (fun x y => y < x) := by
      have hc := zzLegDown_chain_gt S a b hS hba
      rw [← List.map_singleton, ← List.map_append, List.isChain_map]
      exact hc.imp fun _ _ h => hg h
    have hsc := zz_scan_strictDown_turn i ((zzLegDown S a b).map g) (by simp [zzLegDown])
      (g (b * S)) (g (b * S + 1)) (tl.map g) hdec (hg (by omega))
    rw [hsc]
    have hlen : ((zzLegDown S a b).map g).length = S := by simp [zzLegDown_length S a b hS]
    have hlast : ((zzLegDown S a b).map g).getLast (by simp [zzLegDown]) = g (b * S + 1) := by
      rw [List.getLast_map (by simp [zzLegDown]), zzLegDown_getLast]
    have hih := zz_scan_bodyEnd g hg S hS (i + S) .up (b :: c :: rest) hrest
    simp only [htl, ↓reduceIte, List.map_cons] at hih
    simp only [hlen, hlast, hih, zzExpectedTail, zzMkFrac, hsub1, hsub2]

private theorem zz_scanLocalFractals_eq (g : Nat → P) (hg : StrictMono g) (S : Nat) (hS : 4 ≤ S)
    (d : Dir) (vs : List Nat) (hv : ValidZZ d vs) :
    scanLocalFractals (zzPtMergedFrom 0 ((zzVals S d vs).map g)) =
      zzExpectedFracs g hg S hS d vs hv := by
  match d, vs with
  | _, [] => exact False.elim hv
  | _, [_] => exact False.elim hv
  | .up, a :: b :: rest =>
    have hscan := zz_scan_bodyEnd g hg S hS 1 .up (a :: b :: rest) hv
    obtain ⟨tl, htl⟩ := zzBodyEnd_head2 S hS .up a b rest
    unfold scanLocalFractals
    simp only [zzVals, ↓reduceIte, htl, List.map_cons] at hscan ⊢
    rw [zz_scan_step_bottom 0 (g (a * S + 1)) (g (a * S)) (g (a * S + 1)) (tl.map g)
      (hg (by omega)) (hg (by omega))]
    rw [hscan]
    rfl
  | .down, a :: b :: rest =>
    have ha1 : 1 ≤ a := zzHeadGe1 .down a b rest hv
    have hmul : 1 * S ≤ a * S := Nat.mul_le_mul_right S ha1
    have hscan := zz_scan_bodyEnd g hg S hS 1 .down (a :: b :: rest) hv
    obtain ⟨tl, htl⟩ := zzBodyEnd_head2 S hS .down a b rest
    unfold scanLocalFractals
    simp only [zzVals, reduceCtorEq, ↓reduceIte, htl, List.map_cons] at hscan ⊢
    rw [zz_scan_step_top 0 (g (a * S - 1)) (g (a * S)) (g (a * S - 1)) (tl.map g)
      (hg (by omega)) (hg (by omega))]
    rw [hscan]
    rfl

private theorem zz_hull_three_lo_hi {a b c : P} :
    (hullInterval (zzPtBar a) [zzPtBar b, zzPtBar c]).lo = min (min a b) c ∧
    (hullInterval (zzPtBar a) [zzPtBar b, zzPtBar c]).hi = max (max a b) c := by
  simp [hullInterval, zzPtBar]

private theorem zz_validPenPair_up_step (g : Nat → P) (hg : StrictMono g) (r : PenRule)
    (S : Nat) (hS : r.minMergedSpan + r.minRawSpan + 4 ≤ S)
    (k a b : Nat) (ha : 1 ≤ a) (hab : a < b) (vals : List Nat)
    (hslice : (vals.drop (k + 1)).take (S + 1) = zzLegUp S a b ++ [b * S]) :
    ValidPenPair r (zzPtMergedFrom 0 (vals.map g))
      (zzMkFrac g hg S (by omega) k .up a ha)
      (zzMkFrac g hg S (by omega) (k + S) .down b (Nat.le_trans ha (Nat.le_of_lt hab))) := by
  have hS4 : 4 ≤ S := by omega
  have hmul : (a + 1) * S ≤ b * S := Nat.mul_le_mul_right S hab
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hbmul : 1 * S ≤ b * S := Nat.mul_le_mul_right S (by omega)
  refine ⟨by simp [zzMkFrac], by simp [zzMkFrac]; omega,
    by simp [zzMkFrac, LocalFractal.center]; omega,
    by simp [zzMkFrac, LocalFractal.extremeAt, zzPtMerged, MergedBar.singleton]; omega,
    ?_, ?_, ?_⟩
  · have hlt : g (a * S) < g (b * S) := hg (by omega)
    simp [zzMkFrac, zzPtMerged, MergedBar.singleton, zzPtBar, Bar.strictUp, hlt]
  · intro _
    have hlt1 : g (a * S) ≤ g (a * S + 1) := le_of_lt (hg (by omega))
    have hlt2 : g (b * S - 1) ≤ g (b * S) := le_of_lt (hg (by omega))
    have hrA : (zzMkFrac g hg S hS4 k .up a ha).range.lo = g (a * S) ∧
        (zzMkFrac g hg S hS4 k .up a ha).range.hi = g (a * S + 1) := by
      unfold zzMkFrac LocalFractal.range
      simp only [zzPtMerged, MergedBar.singleton, zz_hull_three_lo_hi,
        min_eq_left hlt1, max_eq_right hlt1, max_self, and_self]
    have hrB : (zzMkFrac g hg S hS4 (k + S) .down b (Nat.le_trans ha (Nat.le_of_lt hab))).range.lo = g (b * S - 1) ∧
        (zzMkFrac g hg S hS4 (k + S) .down b (Nat.le_trans ha (Nat.le_of_lt hab))).range.hi = g (b * S) := by
      unfold zzMkFrac LocalFractal.range
      simp only [zzPtMerged, MergedBar.singleton, zz_hull_three_lo_hi,
        min_eq_right hlt2, max_eq_left hlt2, min_self, and_self]
    simp only [zzMkFrac, ↓reduceIte, Bar.strictUp]
    change (zzMkFrac g hg S hS4 k .up a ha).range.lo <
      (zzMkFrac g hg S hS4 (k + S) .down b (Nat.le_trans ha (Nat.le_of_lt hab))).range.lo ∧
      (zzMkFrac g hg S hS4 k .up a ha).range.hi <
      (zzMkFrac g hg S hS4 (k + S) .down b (Nat.le_trans ha (Nat.le_of_lt hab))).range.hi
    rw [hrA.1, hrA.2, hrB.1, hrB.2]
    exact ⟨hg (by omega), hg (by omega)⟩
  · have hcenterA : (zzMkFrac g hg S hS4 k .up a ha).center = k + 1 := rfl
    have hcenterB : (zzMkFrac g hg S hS4 (k + S) .down b (Nat.le_trans ha (Nat.le_of_lt hab))).center = k + S + 1 := rfl
    have hsub : k + S + 1 - (k + 1) + 1 = S + 1 := by omega
    rw [hcenterA, hcenterB, hsub, zzPtMergedFrom_drop, zzPtMergedFrom_take,
      ← List.map_drop, ← List.map_take, hslice]
    rw [List.all_eq_true]
    intro m hm
    have hmem : ∀ {i : Nat} {ys : List Nat} {m : MergedBar P},
        m ∈ zzPtMergedFrom i (ys.map g) → ∃ x ∈ ys, m.range = zzPtBar (g x) := by
      intro i ys
      induction ys generalizing i with
      | nil => intro m hm; simp [zzPtMergedFrom] at hm
      | cons y yt ih =>
        intro m hm
        simp only [List.map_cons, zzPtMergedFrom, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact ⟨y, List.mem_cons_self, rfl⟩
        · obtain ⟨x, hx, hrx⟩ := ih hm'
          exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩
    obtain ⟨x, hx, hrx⟩ := hmem hm
    have hbounds : a * S ≤ x ∧ x ≤ b * S := by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx1 | rfl
      · exact zzLegUp_bounds S a b hS4 hab x hx1
      · omega
    have heA : (zzMkFrac g hg S hS4 k .up a ha).extreme = g (a * S) := rfl
    have heB : (zzMkFrac g hg S hS4 (k + S) .down b (Nat.le_trans ha (Nat.le_of_lt hab))).extreme = g (b * S) := rfl
    rw [heA, heB, hrx, min_eq_left (hg.monotone (by omega)), max_eq_right (hg.monotone (by omega))]
    simp [zzPtBar, hg.monotone hbounds.1, hg.monotone hbounds.2]

private theorem zz_validPenPair_down_step (g : Nat → P) (hg : StrictMono g) (r : PenRule)
    (S : Nat) (hS : r.minMergedSpan + r.minRawSpan + 4 ≤ S)
    (k a b : Nat) (hb : 1 ≤ b) (hba : b < a) (vals : List Nat)
    (hslice : (vals.drop (k + 1)).take (S + 1) = zzLegDown S a b ++ [b * S]) :
    ValidPenPair r (zzPtMergedFrom 0 (vals.map g))
      (zzMkFrac g hg S (by omega) k .down a (Nat.le_trans hb (Nat.le_of_lt hba)))
      (zzMkFrac g hg S (by omega) (k + S) .up b hb) := by
  have hS4 : 4 ≤ S := by omega
  have ha : 1 ≤ a := Nat.le_trans hb (Nat.le_of_lt hba)
  have hmul : (b + 1) * S ≤ a * S := Nat.mul_le_mul_right S hba
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hamul : 1 * S ≤ a * S := Nat.mul_le_mul_right S ha
  refine ⟨by simp [zzMkFrac], by simp [zzMkFrac]; omega,
    by simp [zzMkFrac, LocalFractal.center]; omega,
    by simp [zzMkFrac, LocalFractal.extremeAt, zzPtMerged, MergedBar.singleton]; omega,
    ?_, ?_, ?_⟩
  · have hlt : g (b * S) < g (a * S) := hg (by omega)
    simp [zzMkFrac, zzPtMerged, MergedBar.singleton, zzPtBar, Bar.strictUp, hlt]
  · intro _
    have hlt1 : g (a * S - 1) ≤ g (a * S) := le_of_lt (hg (by omega))
    have hlt2 : g (b * S) ≤ g (b * S + 1) := le_of_lt (hg (by omega))
    have hrA : (zzMkFrac g hg S hS4 k .down a ha).range.lo = g (a * S - 1) ∧
        (zzMkFrac g hg S hS4 k .down a ha).range.hi = g (a * S) := by
      unfold zzMkFrac LocalFractal.range
      simp only [zzPtMerged, MergedBar.singleton, zz_hull_three_lo_hi,
        min_eq_right hlt1, max_eq_left hlt1, min_self, and_self]
    have hrB : (zzMkFrac g hg S hS4 (k + S) .up b hb).range.lo = g (b * S) ∧
        (zzMkFrac g hg S hS4 (k + S) .up b hb).range.hi = g (b * S + 1) := by
      unfold zzMkFrac LocalFractal.range
      simp only [zzPtMerged, MergedBar.singleton, zz_hull_three_lo_hi,
        min_eq_left hlt2, max_eq_right hlt2, max_self, and_self]
    simp only [zzMkFrac, reduceCtorEq, ↓reduceIte, Bar.strictUp]
    change (zzMkFrac g hg S hS4 (k + S) .up b hb).range.lo <
      (zzMkFrac g hg S hS4 k .down a ha).range.lo ∧
      (zzMkFrac g hg S hS4 (k + S) .up b hb).range.hi <
      (zzMkFrac g hg S hS4 k .down a ha).range.hi
    rw [hrA.1, hrA.2, hrB.1, hrB.2]
    exact ⟨hg (by omega), hg (by omega)⟩
  · have hcenterA : (zzMkFrac g hg S hS4 k .down a ha).center = k + 1 := rfl
    have hcenterB : (zzMkFrac g hg S hS4 (k + S) .up b hb).center = k + S + 1 := rfl
    have hsub : k + S + 1 - (k + 1) + 1 = S + 1 := by omega
    rw [hcenterA, hcenterB, hsub, zzPtMergedFrom_drop, zzPtMergedFrom_take,
      ← List.map_drop, ← List.map_take, hslice]
    rw [List.all_eq_true]
    intro m hm
    have hmem : ∀ {i : Nat} {ys : List Nat} {m : MergedBar P},
        m ∈ zzPtMergedFrom i (ys.map g) → ∃ x ∈ ys, m.range = zzPtBar (g x) := by
      intro i ys
      induction ys generalizing i with
      | nil => intro m hm; simp [zzPtMergedFrom] at hm
      | cons y yt ih =>
        intro m hm
        simp only [List.map_cons, zzPtMergedFrom, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact ⟨y, List.mem_cons_self, rfl⟩
        · obtain ⟨x, hx, hrx⟩ := ih hm'
          exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩
    obtain ⟨x, hx, hrx⟩ := hmem hm
    have hbounds : b * S ≤ x ∧ x ≤ a * S := by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx1 | rfl
      · exact zzLegDown_bounds S a b hS4 hba x hx1
      · omega
    have heA : (zzMkFrac g hg S hS4 k .down a ha).extreme = g (a * S) := rfl
    have heB : (zzMkFrac g hg S hS4 (k + S) .up b hb).extreme = g (b * S) := rfl
    rw [heA, heB, hrx, min_eq_right (hg.monotone (by omega)), max_eq_left (hg.monotone (by omega))]
    simp [zzPtBar, hg.monotone hbounds.1, hg.monotone hbounds.2]

private theorem zz_validPenPair_bodyEnd
    (g : Nat → P) (hg : StrictMono g) (r : PenRule) (S : Nat)
    (hS : r.minMergedSpan + r.minRawSpan + 4 ≤ S)
    (pref tail : List Nat) (hpref : 1 ≤ pref.length)
    (d : Dir) (a b : Nat) (rest : List Nat) (hv : ValidZZ d (a :: b :: rest)) :
    (zzMkFrac g hg S (by omega) (pref.length - 1) d a (zzHeadGe1 d a b rest hv) ::
      zzExpectedTail g hg S (by omega) pref.length d (a :: b :: rest) hv).IsChain
      (ValidPenPair r (zzPtMergedFrom 0 ((pref ++ zzBodyEnd S d (a :: b :: rest) ++ tail).map g))) := by
  have hS4 : 4 ≤ S := by omega
  have hsub : pref.length - 1 + S = pref.length + S - 1 := by omega
  have hadd1 : pref.length - 1 + 1 = pref.length := by omega
  cases rest with
  | nil =>
    cases d with
    | up =>
      have hslice : ((pref ++ zzBodyEnd S .up [a, b] ++ tail).drop (pref.length - 1 + 1)).take (S + 1) =
          zzLegUp S a b ++ [b * S] := by
        rw [hadd1, List.append_assoc, List.drop_left]
        simp only [zzBodyEnd, List.append_assoc, List.cons_append, List.nil_append]
        rw [List.take_append, zzLegUp_length S a b hS4,
          List.take_of_length_le (by rw [zzLegUp_length S a b hS4]; omega)]
        simp
      have hstep := zz_validPenPair_up_step g hg r S hS (pref.length - 1) a b hv.1 hv.2
        (pref ++ zzBodyEnd S .up [a, b] ++ tail) hslice
      simp only [zzExpectedTail, List.isChain_cons_cons, List.isChain_singleton, and_true]
      simpa only [hsub] using hstep
    | down =>
      have hslice : ((pref ++ zzBodyEnd S .down [a, b] ++ tail).drop (pref.length - 1 + 1)).take (S + 1) =
          zzLegDown S a b ++ [b * S] := by
        rw [hadd1, List.append_assoc, List.drop_left]
        simp only [zzBodyEnd, List.append_assoc, List.cons_append, List.nil_append]
        rw [List.take_append, zzLegDown_length S a b hS4,
          List.take_of_length_le (by rw [zzLegDown_length S a b hS4]; omega)]
        simp
      have hstep := zz_validPenPair_down_step g hg r S hS (pref.length - 1) a b hv.1 hv.2
        (pref ++ zzBodyEnd S .down [a, b] ++ tail) hslice
      simp only [zzExpectedTail, List.isChain_cons_cons, List.isChain_singleton, and_true]
      simpa only [hsub] using hstep
  | cons c rest' =>
    cases d with
    | up =>
      have hslice : ((pref ++ zzBodyEnd S .up (a :: b :: c :: rest') ++ tail).drop (pref.length - 1 + 1)).take (S + 1) =
          zzLegUp S a b ++ [b * S] := by
        obtain ⟨tl, htl⟩ := zzBodyEnd_head2 S hS4 .down b c rest'
        rw [hadd1, List.append_assoc, List.drop_left]
        simp only [zzBodyEnd, htl, List.append_assoc, List.cons_append]
        rw [List.take_append, zzLegUp_length S a b hS4,
          List.take_of_length_le (by rw [zzLegUp_length S a b hS4]; omega)]
        simp
      have hstep := zz_validPenPair_up_step g hg r S hS (pref.length - 1) a b hv.1 hv.2.1
        (pref ++ zzBodyEnd S .up (a :: b :: c :: rest') ++ tail) hslice
      have hrec := zz_validPenPair_bodyEnd g hg r S hS (pref ++ zzLegUp S a b) tail
        (by simp [zzLegUp_length S a b hS4]; omega) .down b c rest' hv.2.2
      have hlen_p : (pref ++ zzLegUp S a b).length = pref.length + S := by
        simp [zzLegUp_length S a b hS4]
      have hval_eq : (pref ++ zzLegUp S a b) ++ zzBodyEnd S .down (b :: c :: rest') ++ tail =
          pref ++ zzBodyEnd S .up (a :: b :: c :: rest') ++ tail := by
        simp [zzBodyEnd, List.append_assoc]
      rw [hlen_p, hval_eq] at hrec
      simp only [zzExpectedTail, List.isChain_cons_cons]
      exact ⟨by simpa only [hsub] using hstep, hrec⟩
    | down =>
      have hslice : ((pref ++ zzBodyEnd S .down (a :: b :: c :: rest') ++ tail).drop (pref.length - 1 + 1)).take (S + 1) =
          zzLegDown S a b ++ [b * S] := by
        obtain ⟨tl, htl⟩ := zzBodyEnd_head2 S hS4 .up b c rest'
        rw [hadd1, List.append_assoc, List.drop_left]
        simp only [zzBodyEnd, htl, List.append_assoc, List.cons_append]
        rw [List.take_append, zzLegDown_length S a b hS4,
          List.take_of_length_le (by rw [zzLegDown_length S a b hS4]; omega)]
        simp
      have hstep := zz_validPenPair_down_step g hg r S hS (pref.length - 1) a b hv.1 hv.2.1
        (pref ++ zzBodyEnd S .down (a :: b :: c :: rest') ++ tail) hslice
      have hrec := zz_validPenPair_bodyEnd g hg r S hS (pref ++ zzLegDown S a b) tail
        (by simp [zzLegDown_length S a b hS4]; omega) .up b c rest' hv.2.2
      have hlen_p : (pref ++ zzLegDown S a b).length = pref.length + S := by
        simp [zzLegDown_length S a b hS4]
      have hval_eq : (pref ++ zzLegDown S a b) ++ zzBodyEnd S .up (b :: c :: rest') ++ tail =
          pref ++ zzBodyEnd S .down (a :: b :: c :: rest') ++ tail := by
        simp [zzBodyEnd, List.append_assoc]
      rw [hlen_p, hval_eq] at hrec
      simp only [zzExpectedTail, List.isChain_cons_cons]
      exact ⟨by simpa only [hsub] using hstep, hrec⟩

private theorem zz_connectPivots_orderRel {A B : Type*} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (a₁ : RetainedFractal A) (a₂ : RetainedFractal B)
    (l₁ : List (LocalFractal A)) (l₂ : List (LocalFractal B))
    (ha : a₁.pivot.kind = a₂.pivot.kind ∧ f.apply a₁.pivot.extreme = a₂.pivot.extreme)
    (hl : List.Forall₂ (fun x y => x.kind = y.kind ∧ f.apply x.extreme = y.extreme) l₁ l₂)
    (hs₁ : (a₁.pivot :: l₁).IsChain fun x y => x.kind ≠ y.kind ∧ x.first + 3 ≤ y.first)
    (hs₂ : (a₂.pivot :: l₂).IsChain fun x y => x.kind ≠ y.kind ∧ x.first + 3 ≤ y.first) :
    List.Forall₂ (PenOrderRel f) (connectPivots a₁ l₁) (connectPivots a₂ l₂) := by
  induction hl generalizing a₁ a₂ with
  | nil => simp [connectPivots]
  | @cons x₁ x₂ t₁ t₂ hx ht ih =>
    simp only [List.isChain_cons_cons] at hs₁ hs₂
    unfold connectPivots
    have hd₁ : a₁.pivot.kind ≠ x₁.kind ∧ a₁.pivot.first + 3 ≤ x₁.first := hs₁.1
    have hd₂ : a₂.pivot.kind ≠ x₂.kind ∧ a₂.pivot.first + 3 ≤ x₂.first := hs₂.1
    rw [dite_eq_left hd₁, dite_eq_left hd₂]
    refine .cons ?_ (ih ⟨x₁, some a₁.pivot, _⟩ ⟨x₂, some a₂.pivot, _⟩ hx hs₁.2 hs₂.2)
    refine ⟨?_, ha.2, hx.2⟩
    simp [Pen.dir, ha.1]

private def zzNatFrac (i : Nat) (d : Dir) (v : Nat) (hv : 1 ≤ v) : LocalFractal Nat :=
  match d with
  | .up =>
    ⟨i, zzPtMerged (v + 1) i, zzPtMerged v (i + 1), zzPtMerged (v + 1) (i + 2),
      .bottom, zz_classify_bottom (by omega) (by omega)⟩
  | .down =>
    ⟨i, zzPtMerged (v - 1) i, zzPtMerged v (i + 1), zzPtMerged (v - 1) (i + 2),
      .top, zz_classify_top (by omega) (by omega)⟩

private def zzNatTail : Nat → (d : Dir) → (vs : List Nat) → ValidZZ d vs → List (LocalFractal Nat)
  | _, _, [], hv => False.elim hv
  | _, _, [_], hv => False.elim hv
  | i, .up, [_, b], hv => [zzNatFrac (i + 4) .down b (Nat.le_trans hv.1 (Nat.le_of_lt hv.2))]
  | i, .down, [_, b], hv => [zzNatFrac (i + 4) .up b hv.1]
  | i, .up, _ :: b :: c :: rest, hv =>
    zzNatFrac (i + 4) .down b (Nat.le_trans hv.1 (Nat.le_of_lt hv.2.1)) ::
      zzNatTail (i + 4) .down (b :: c :: rest) hv.2.2
  | i, .down, _ :: b :: c :: rest, hv =>
    zzNatFrac (i + 4) .up b hv.1 ::
      zzNatTail (i + 4) .up (b :: c :: rest) hv.2.2

private def zzNatFracs (d : Dir) (vs : List Nat) (hv : ValidZZ d vs) : List (LocalFractal Nat) :=
  match vs, hv with
  | a :: b :: rest, hv =>
    zzNatFrac 0 d a (zzHeadGe1 d a b rest hv) :: zzNatTail 0 d (a :: b :: rest) hv

private def zzNatPens (d : Dir) (vs : List Nat) (hv : ValidZZ d vs) : List (Pen Nat) :=
  match zzNatFracs d vs hv with
  | [] => []
  | a :: as => connectPivots ⟨a, none, by simp⟩ as

private theorem zzNatTail_sep (i : Nat) (d : Dir) (a b : Nat) (rest : List Nat)
    (hv : ValidZZ d (a :: b :: rest)) :
    (zzNatFrac i d a (zzHeadGe1 d a b rest hv) :: zzNatTail i d (a :: b :: rest) hv).IsChain
      (fun x y => x.kind ≠ y.kind ∧ x.first + 3 ≤ y.first) := by
  cases rest with
  | nil =>
    cases d <;> simp [zzNatTail, zzNatFrac]
  | cons c rest' =>
    cases d with
    | up =>
      simp only [zzNatTail, List.isChain_cons_cons]
      exact ⟨by simp [zzNatFrac], zzNatTail_sep (i + 4) .down b c rest' hv.2.2⟩
    | down =>
      simp only [zzNatTail, List.isChain_cons_cons]
      exact ⟨by simp [zzNatFrac], zzNatTail_sep (i + 4) .up b c rest' hv.2.2⟩

private theorem zzExpectedTail_rel (g : Nat → P) (hg : StrictMono g) (S : Nat) (hS : 4 ≤ S)
    (i j : Nat) (d : Dir) (vs : List Nat) (hv : ValidZZ d vs) :
    let f : OrderEmb Nat P := embNat (fun n => g (n * S))
      (fun x y hxy => hg (Nat.mul_lt_mul_of_pos_right hxy (by omega)))
    List.Forall₂ (fun x y => x.kind = y.kind ∧ f.apply x.extreme = y.extreme)
      (zzNatTail i d vs hv) (zzExpectedTail g hg S hS j d vs hv) := by
  match d, vs with
  | _, [] => exact False.elim hv
  | _, [_] => exact False.elim hv
  | .up, [_, _] =>
    simp [zzNatTail, zzExpectedTail, zzNatFrac, zzMkFrac, LocalFractal.extreme, zzPtMerged,
      MergedBar.singleton, zzPtBar, embNat, OrderEmb.strict]
  | .down, [_, _] =>
    simp [zzNatTail, zzExpectedTail, zzNatFrac, zzMkFrac, LocalFractal.extreme, zzPtMerged,
      MergedBar.singleton, zzPtBar, embNat, OrderEmb.strict]
  | .up, _ :: b :: c :: rest =>
    refine .cons ?_ (zzExpectedTail_rel g hg S hS (i + 4) (j + S) .down (b :: c :: rest) hv.2.2)
    simp [zzNatFrac, zzMkFrac, LocalFractal.extreme, zzPtMerged, MergedBar.singleton, zzPtBar,
      embNat, OrderEmb.strict]
  | .down, _ :: b :: c :: rest =>
    refine .cons ?_ (zzExpectedTail_rel g hg S hS (i + 4) (j + S) .up (b :: c :: rest) hv.2.2)
    simp [zzNatFrac, zzMkFrac, LocalFractal.extreme, zzPtMerged, MergedBar.singleton, zzPtBar,
      embNat, OrderEmb.strict]

private theorem zz_parsePens_orderRel
    (g : Nat → P) (hg : StrictMono g) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (d : Dir) (a b : Nat) (rest : List Nat) (hv : ValidZZ d (a :: b :: rest)) :
    let S := r.minMergedSpan + r.minRawSpan + 4
    let f : OrderEmb Nat P := embNat (fun n => g (n * S))
      (fun x y hxy => hg (Nat.mul_lt_mul_of_pos_right hxy (by omega)))
    let xs : List (Bar P) := ((zzVals S d (a :: b :: rest)).map g).map zzPtBar
    List.Forall₂ (PenOrderRel f)
      (zzNatPens d (a :: b :: rest) hv)
      (parsePens r (klineNormalize policy xs) tie) := by
  intro S f xs
  have hS : r.minMergedSpan + r.minRawSpan + 4 ≤ S := le_rfl
  have hS4 : 4 ≤ S := by omega
  have hne : ((zzVals S d (a :: b :: rest)).map g).IsChain (· ≠ ·) := by
    rw [List.isChain_map]
    exact (zzVals_adj_ne S hS4 d (a :: b :: rest) hv).imp fun _ _ h => hg.injective.ne h
  have hkn : klineNormalize policy xs = zzPtMergedFrom 0 ((zzVals S d (a :: b :: rest)).map g) :=
    zz_klineNormalize_eq policy _ hne
  have hfree : IsInclusionFree (zzPtMergedFrom 0 ((zzVals S d (a :: b :: rest)).map g)) :=
    zzPtMergedFrom_isInclusionFree 0 _ hne
  have hscan := zz_scanLocalFractals_eq g hg S hS4 d (a :: b :: rest) hv
  have hvp_chain : (zzExpectedFracs g hg S hS4 d (a :: b :: rest) hv).IsChain
      (ValidPenPair r (zzPtMergedFrom 0 ((zzVals S d (a :: b :: rest)).map g))) := by
    have h0 := zz_validPenPair_bodyEnd g hg r S hS
      [if d = .up then a * S + 1 else a * S - 1] [] (by simp) d a b rest hv
    simpa [zzExpectedFracs, zzVals] using h0
  have hscan_chain : (scanLocalFractals (zzPtMergedFrom 0 ((zzVals S d (a :: b :: rest)).map g))).IsChain
      (ValidPenPair r (zzPtMergedFrom 0 ((zzVals S d (a :: b :: rest)).map g))) := by
    rw [hscan]; exact hvp_chain
  have hpiv : penPivots r (zzPtMergedFrom 0 ((zzVals S d (a :: b :: rest)).map g)) tie =
      zzExpectedFracs g hg S hS4 d (a :: b :: rest) hv := by
    rw [← hscan]
    exact (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r _ hfree hscan_chain).2.2.2 tie
  rw [hkn]
  unfold parsePens
  rw [hpiv]
  unfold zzNatPens zzNatFracs zzExpectedFracs
  dsimp only
  have hsep1 := zzNatTail_sep 0 d a b rest hv
  have hsep2 : (zzMkFrac g hg S hS4 0 d a (zzHeadGe1 d a b rest hv) ::
      zzExpectedTail g hg S hS4 1 d (a :: b :: rest) hv).IsChain
      (fun x y => x.kind ≠ y.kind ∧ x.first + 3 ≤ y.first) :=
    hvp_chain.imp fun _ _ h => ⟨h.1, h.2.1⟩
  have ha_rel : (zzNatFrac 0 d a (zzHeadGe1 d a b rest hv)).kind =
      (zzMkFrac g hg S hS4 0 d a (zzHeadGe1 d a b rest hv)).kind ∧
      f.apply (zzNatFrac 0 d a (zzHeadGe1 d a b rest hv)).extreme =
      (zzMkFrac g hg S hS4 0 d a (zzHeadGe1 d a b rest hv)).extreme := by
    cases d <;> simp [zzNatFrac, zzMkFrac, LocalFractal.extreme, zzPtMerged, MergedBar.singleton,
      zzPtBar, f, embNat, OrderEmb.strict]
  exact zz_connectPivots_orderRel f _ _ _ _ ha_rel
    (zzExpectedTail_rel g hg S hS4 0 1 d (a :: b :: rest) hv) hsep1 hsep2

private def vs4b6 : List Nat :=
  [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7, 3, 8]

private theorem vs4b6_valid : ValidZZ .down vs4b6 := by
  simp only [vs4b6, ValidZZ]
  omega

private theorem zzNatPens_isChain (d : Dir) (a b : Nat) (rest : List Nat)
    (hv : ValidZZ d (a :: b :: rest)) :
    (zzNatPens d (a :: b :: rest) hv).IsChain penLinks := by
  unfold zzNatPens zzNatFracs
  exact connectPivots_isChain_links _ _

private theorem vs4b6_nat_eval :
    let ss := segmentTrace .main (zzNatPens .down vs4b6 vs4b6_valid) 0
    (match ss[1]?, ss[2]? with
     | some s₁, some s₂ =>
       s₁.endedBy.isSome && s₂.endedBy.isSome &&
       (s₁.a.dir == .up) && (s₂.a.dir == .down) &&
       (s₁.toSeg.exit == s₂.toSeg.entry) &&
       ((standardizeSegment s₁).2 != (standardizeSegment s₂).1) &&
       decide (s₁.toSeg.entry < s₁.toSeg.range.hi) &&
       decide (s₁.toSeg.exit < s₁.toSeg.range.hi) &&
       decide (s₂.toSeg.range.lo < s₂.toSeg.entry) &&
       decide (s₂.toSeg.range.lo < s₂.toSeg.exit)
     | _, _ => false) = true := by
  decide +kernel

private theorem forall₂_getElem?_some {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) {i : Nat} {a : α}
    (ha : l₁[i]? = some a) : ∃ b, l₂[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hr _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨_, rfl, hr⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at ha ⊢
      exact ih ha

end ZigzagPipeline

public section

/-- 主配置下「端点标准化之后恒为首尾相连折线」的存在性否证：若价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`），则对任意初始包含策略 `policy`、
笔规则 `r` 与破平策略 `tie`，存在原始 K 线列 `xs`（证明中以手给点价折线族构造），
使 `segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0` 中存在相邻第 `i`、
第 `i + 1` 条均已确认的线段 `s₁`、`s₂`，
满足真实端价相接（`s₁.toSeg.exit = s₂.toSeg.entry`）而 `(standardizeSegment s₁).2 ≠ (standardizeSegment s₂).1`。 -/
theorem fm33_standardizeSegment_not_polyline (hinf : fm33HasInfiniteAsc P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :
    ∃ (xs : List (Bar P)) (i : Nat) (s₁ s₂ : Segment P),
      let ss := segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0
      ss[i]? = some s₁ ∧ ss[i + 1]? = some s₂ ∧
      s₁.endedBy.isSome = true ∧ s₂.endedBy.isSome = true ∧
      s₁.toSeg.exit = s₂.toSeg.entry ∧
      (standardizeSegment s₁).2 ≠ (standardizeSegment s₂).1 := by
  obtain ⟨g, hg⟩ := hinf
  let S := r.minMergedSpan + r.minRawSpan + 4
  let f : OrderEmb Nat P := embNat (fun n => g (n * S))
    (fun x y hxy => hg (Nat.mul_lt_mul_of_pos_right hxy (by omega)))
  let xs : List (Bar P) := ((zzVals S .down vs4b6).map g).map zzPtBar
  have hrel := zz_parsePens_orderRel g hg policy r tie .down 9 5
    [8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7, 3, 8] vs4b6_valid
  have hch1 := zzNatPens_isChain .down 9 5
    [8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7, 3, 8] vs4b6_valid
  have hch2 := parsePens_klineNormalize_isChain_links policy r xs tie
  have htr : List.Forall₂ (SegOrderRel f)
      (segmentTrace .main (zzNatPens .down vs4b6 vs4b6_valid) 0)
      (segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0) :=
    segmentTrace_orderRel f .main 0 hch1 hch2 hrel
  have hev := vs4b6_nat_eval
  dsimp only at hev
  cases h1 : (segmentTrace .main (zzNatPens .down vs4b6 vs4b6_valid) 0)[1]? with
  | none => simp [h1] at hev
  | some t₁ =>
    cases h2 : (segmentTrace .main (zzNatPens .down vs4b6 vs4b6_valid) 0)[2]? with
    | none => simp [h1, h2] at hev
    | some t₂ =>
      simp only [h1, h2, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hev
      obtain ⟨s₁, hs₁, hr₁⟩ := forall₂_getElem?_some htr h1
      obtain ⟨s₂, hs₂, hr₂⟩ := forall₂_getElem?_some htr h2
      refine ⟨xs, 1, s₁, s₂, hs₁, hs₂, ?_, ?_, ?_, ?_⟩
      · rw [← hr₁.2.1]; exact hev.1.1.1.1.1.1.1.1.1
      · rw [← hr₂.2.1]; exact hev.1.1.1.1.1.1.1.1.2
      · rw [← hr₁.exit, ← hr₂.entry, hev.1.1.1.1.1.2]
      · rw [← hr₁.standardize.2, ← hr₂.standardize.1]
        intro heq
        exact hev.1.1.1.1.2 ((emb_eq_iff' f _ _).mp heq)

/-- 最高点或最低点严格不在端点的已确认线段存在性：若价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`），则对任意初始包含策略 `policy`、
笔规则 `r` 与破平策略 `tie`，存在原始 K 线列 `xs`，
使 `segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0` 中同时存在已确认向上段 `sUp`（`sUp.toSeg.entry < sUp.toSeg.range.hi` 且 `sUp.toSeg.exit < sUp.toSeg.range.hi`）与已确认向下段 `sDn`（`sDn.toSeg.range.lo < sDn.toSeg.entry` 且 `sDn.toSeg.range.lo < sDn.toSeg.exit`）。 -/
theorem fm33_exists_confirmed_segment_strict_internal_extreme (hinf : fm33HasInfiniteAsc P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) :
    ∃ (xs : List (Bar P)) (sUp sDn : Segment P),
      let ss := segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0
      sUp ∈ ss ∧ sUp.a.dir = .up ∧ sUp.endedBy.isSome = true ∧
      sUp.toSeg.entry < sUp.toSeg.range.hi ∧ sUp.toSeg.exit < sUp.toSeg.range.hi ∧
      sDn ∈ ss ∧ sDn.a.dir = .down ∧ sDn.endedBy.isSome = true ∧
      sDn.toSeg.range.lo < sDn.toSeg.entry ∧ sDn.toSeg.range.lo < sDn.toSeg.exit := by
  obtain ⟨g, hg⟩ := hinf
  let S := r.minMergedSpan + r.minRawSpan + 4
  let f : OrderEmb Nat P := embNat (fun n => g (n * S))
    (fun x y hxy => hg (Nat.mul_lt_mul_of_pos_right hxy (by omega)))
  let xs : List (Bar P) := ((zzVals S .down vs4b6).map g).map zzPtBar
  have hrel := zz_parsePens_orderRel g hg policy r tie .down 9 5
    [8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7, 3, 8] vs4b6_valid
  have hch1 := zzNatPens_isChain .down 9 5
    [8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7, 3, 8] vs4b6_valid
  have hch2 := parsePens_klineNormalize_isChain_links policy r xs tie
  have htr : List.Forall₂ (SegOrderRel f)
      (segmentTrace .main (zzNatPens .down vs4b6 vs4b6_valid) 0)
      (segmentTrace .main (parsePens r (klineNormalize policy xs) tie) 0) :=
    segmentTrace_orderRel f .main 0 hch1 hch2 hrel
  have hev := vs4b6_nat_eval
  dsimp only at hev
  cases h1 : (segmentTrace .main (zzNatPens .down vs4b6 vs4b6_valid) 0)[1]? with
  | none => simp [h1] at hev
  | some t₁ =>
    cases h2 : (segmentTrace .main (zzNatPens .down vs4b6 vs4b6_valid) 0)[2]? with
    | none => simp [h1, h2] at hev
    | some t₂ =>
      simp only [h1, h2, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hev
      obtain ⟨s₁, hs₁, hr₁⟩ := forall₂_getElem?_some htr h1
      obtain ⟨s₂, hs₂, hr₂⟩ := forall₂_getElem?_some htr h2
      refine ⟨xs, s₁, s₂, List.mem_of_getElem? hs₁, ?_, ?_, ?_, ?_,
        List.mem_of_getElem? hs₂, ?_, ?_, ?_, ?_⟩
      · rw [← hr₁.2.2.1]; exact hev.1.1.1.1.1.1.1.2
      · rw [← hr₁.2.1]; exact hev.1.1.1.1.1.1.1.1.1
      · rw [← hr₁.entry, hr₁.range]; exact (emb_lt_iff' f _ _).mpr hev.1.1.1.2
      · rw [← hr₁.exit, hr₁.range]; exact (emb_lt_iff' f _ _).mpr hev.1.1.2
      · rw [← hr₂.2.2.1]; exact hev.1.1.1.1.1.1.2
      · rw [← hr₂.2.1]; exact hev.1.1.1.1.1.1.1.1.2
      · rw [← hr₂.entry, hr₂.range]; exact (emb_lt_iff' f _ _).mpr hev.1.2
      · rw [← hr₂.exit, hr₂.range]; exact (emb_lt_iff' f _ _).mpr hev.2

end


section ErasurePipeline

variable {P : Type u} [LinearOrder P]

private def zz_stackInv (S : List (LocalFractal P)) (botKind : FractalKind)
    (st : List (PenPivotCluster P)) : Prop :=
  st ≠ [] ∧
  (∀ c ∈ st, ∀ m ∈ c.first :: c.laterRev, m.1 ∈ S ∧ m.1.kind = c.first.1.kind) ∧
  st.IsChain (fun a b => a.first.1.kind ≠ b.first.1.kind) ∧
  (∃ b, st.getLast? = some b ∧ b.first.1.kind = botKind)

private theorem zz_linkPivot_mem {edge : LocalFractal P → LocalFractal P → Bool}
    {prior : Option (PenPivotCluster P)} {x : LocalFractal P} {m : LocalFractal P × List (LocalFractal P)}
    (h : penPivots.linkPivot edge prior x = some m) :
    m.1 = x := by
  cases prior with
  | none =>
    simp [penPivots.linkPivot] at h
    rw [← h]
  | some a =>
    simp only [penPivots.linkPivot] at h
    cases hhead : ((a.first :: a.laterRev).filter fun p => edge p.1 x).head? with
    | none => rw [hhead] at h; simp at h
    | some p =>
      rw [hhead] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [← h]

private theorem rewindPivots_preserves_zz_stackInv {edge : LocalFractal P → LocalFractal P → Bool}
    {S : List (LocalFractal P)} {botKind : FractalKind} {x : LocalFractal P}
    (hx : x ∈ S) :
    ∀ {st st' : List (PenPivotCluster P)},
      zz_stackInv S botKind st →
      (∀ c, st.head? = some c → x.kind = c.first.1.kind) →
      penPivots.rewindPivots edge x st = some st' →
      zz_stackInv S botKind st'
  | [], _, _, _, h => by simp [penPivots.rewindPivots] at h
  | p :: rest, st', hinv, hhead, hrew => by
    unfold penPivots.rewindPivots at hrew
    split_ifs at hrew with hbet
    · cases hlink : penPivots.linkPivot edge rest.head? x with
      | some m =>
        rw [hlink] at hrew
        simp only [Option.some.injEq] at hrew
        subst hrew
        have hm1 : m.1 = x := zz_linkPivot_mem hlink
        have hxkind : x.kind = p.first.1.kind := hhead p rfl
        refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · intro c hc mem hmem
          rcases List.mem_cons.mp hc with rfl | hc'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem
            exact ⟨by rw [hm1]; exact hx, rfl⟩
          · exact hinv.2.1 c (List.mem_cons_of_mem _ hc') mem hmem
        · cases rest with
          | nil => exact List.isChain_singleton _
          | cons q rest' =>
            obtain ⟨hpq, hrest_ch⟩ := List.isChain_cons_cons.mp hinv.2.2.1
            exact List.isChain_cons_cons.mpr ⟨by rw [hm1, hxkind]; exact hpq, hrest_ch⟩
        · obtain ⟨b, hb, hbk⟩ := hinv.2.2.2
          cases rest with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hb
            subst hb
            exact ⟨⟨m, []⟩, rfl, by rw [hm1, hxkind, hbk]⟩
          | cons q rest' =>
            simp only [List.getLast?_cons_cons] at hb ⊢
            exact ⟨b, hb, hbk⟩
      | none =>
        rw [hlink] at hrew
        cases rest with
        | nil => simp at hrew
        | cons q earlier =>
          cases earlier with
          | nil =>
            simp [penPivots.rewindPivots] at hrew
          | cons r0 earlier' =>
            obtain ⟨hpq, hqch⟩ := List.isChain_cons_cons.mp hinv.2.2.1
            obtain ⟨hqr, hrch⟩ := List.isChain_cons_cons.mp hqch
            have hinv_e : zz_stackInv S botKind (r0 :: earlier') := by
              refine ⟨List.cons_ne_nil _ _, ?_, hrch, ?_⟩
              · intro c hc mem hmem
                exact hinv.2.1 c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)) mem hmem
              · obtain ⟨b, hb, hbk⟩ := hinv.2.2.2
                simp only [List.getLast?_cons_cons] at hb
                exact ⟨b, hb, hbk⟩
            have hkind_r0 : x.kind = r0.first.1.kind := by
              have hxp := hhead p rfl
              cases h1 : p.first.1.kind <;> cases h2 : q.first.1.kind <;> cases h3 : r0.first.1.kind <;>
                simp_all
            exact rewindPivots_preserves_zz_stackInv hx hinv_e
              (fun c hc => by simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; exact hkind_r0) hrew
termination_by st => st.length

private theorem stepPivots_preserves_zz_stackInv {edge : LocalFractal P → LocalFractal P → Bool}
    {S : List (LocalFractal P)} {botKind : FractalKind} {x : LocalFractal P}
    (hx : x ∈ S) {st : List (PenPivotCluster P)} (hinv : zz_stackInv S botKind st) :
    zz_stackInv S botKind (penPivots.stepPivots edge st x) := by
  cases st with
  | nil => exact absurd rfl hinv.1
  | cons a rest =>
    simp only [penPivots.stepPivots]
    split_ifs with heq hkind
    · cases hlink : penPivots.linkPivot edge rest.head? x with
      | none => exact hinv
      | some m =>
        dsimp only
        have hm1 : m.1 = x := zz_linkPivot_mem hlink
        have hxkind : x.kind = a.first.1.kind := by
          simp only [penPivots.equalExtreme, Bool.and_eq_true, decide_eq_true_eq] at heq
          exact heq.1
        refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · intro c hc mem hmem
          rcases List.mem_cons.mp hc with rfl | hc'
          · rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hinv.2.1 a List.mem_cons_self a.first List.mem_cons_self
            · rcases List.mem_cons.mp hmem' with rfl | hmem''
              · exact ⟨by rw [hm1]; exact hx, by rw [hm1]; exact hxkind⟩
              · exact hinv.2.1 a List.mem_cons_self mem (List.mem_cons_of_mem _ hmem'')
          · exact hinv.2.1 c (List.mem_cons_of_mem _ hc') mem hmem
        · cases rest with
          | nil => exact List.isChain_singleton _
          | cons q rest' => exact List.isChain_cons_cons.mpr (List.isChain_cons_cons.mp hinv.2.2.1)
        · obtain ⟨b, hb, hbk⟩ := hinv.2.2.2
          cases rest with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hb
            subst hb
            exact ⟨{ a with laterRev := m :: a.laterRev }, rfl, hbk⟩
          | cons q rest' =>
            simp only [List.getLast?_cons_cons] at hb ⊢
            exact ⟨b, hb, hbk⟩
    · cases hrew : penPivots.rewindPivots edge x (a :: rest) with
      | none => exact hinv
      | some st' =>
        exact rewindPivots_preserves_zz_stackInv hx hinv
          (fun c hc => by simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; exact hkind) hrew
    · cases hlink : penPivots.linkPivot edge (some a) x with
      | some m =>
        dsimp only
        have hm1 : m.1 = x := zz_linkPivot_mem hlink
        refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · intro c hc mem hmem
          rcases List.mem_cons.mp hc with rfl | hc'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem
            exact ⟨by rw [hm1]; exact hx, rfl⟩
          · exact hinv.2.1 c hc' mem hmem
        · exact List.isChain_cons_cons.mpr ⟨by rw [hm1]; exact hkind, hinv.2.2.1⟩
        · obtain ⟨b, hb, hbk⟩ := hinv.2.2.2
          simp only [List.getLast?_cons_cons]
          exact ⟨b, hb, hbk⟩
      | none =>
        cases hrew : penPivots.rewindPivots edge x rest with
        | none => exact hinv
        | some st' =>
          cases rest with
          | nil => simp [penPivots.rewindPivots] at hrew
          | cons q rest' =>
            obtain ⟨haq, hqch⟩ := List.isChain_cons_cons.mp hinv.2.2.1
            have hinv_r : zz_stackInv S botKind (q :: rest') := by
              refine ⟨List.cons_ne_nil _ _, ?_, hqch, ?_⟩
              · intro c hc mem hmem
                exact hinv.2.1 c (List.mem_cons_of_mem _ hc) mem hmem
              · obtain ⟨b, hb, hbk⟩ := hinv.2.2.2
                simp only [List.getLast?_cons_cons] at hb
                exact ⟨b, hb, hbk⟩
            have hkind_q : x.kind = q.first.1.kind := by
              cases h1 : x.kind <;> cases h2 : a.first.1.kind <;> cases h3 : q.first.1.kind <;> simp_all
            exact rewindPivots_preserves_zz_stackInv hx hinv_r
              (fun c hc => by simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; exact hkind_q) hrew

private theorem foldl_stepPivots_zz_stackInv {edge : LocalFractal P → LocalFractal P → Bool}
    {S : List (LocalFractal P)} {botKind : FractalKind}
    (xs : List (LocalFractal P)) (hsub : ∀ x ∈ xs, x ∈ S)
    (st : List (PenPivotCluster P)) (hinv : zz_stackInv S botKind st) :
    zz_stackInv S botKind (xs.foldl (penPivots.stepPivots edge) st) := by
  induction xs generalizing st with
  | nil => exact hinv
  | cons x rest ih =>
    exact ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) _
      (stepPivots_preserves_zz_stackInv (hsub x List.mem_cons_self) hinv)

private theorem zz_rewindPivots_collapses_to_singleton {edge : LocalFractal P → LocalFractal P → Bool}
    {S : List (LocalFractal P)} {bstar : LocalFractal P}
    (hbk : bstar.kind = .bottom)
    (hno_in : ∀ m ∈ S, edge m bstar = false)
    (hbetter : ∀ m ∈ S, m.kind = .bottom → bstar.extreme < m.extreme) :
    ∀ (st : List (PenPivotCluster P)),
      zz_stackInv S .bottom st →
      (∀ c, st.head? = some c → c.first.1.kind = .bottom) →
      penPivots.rewindPivots edge bstar st = some [⟨(bstar, []), []⟩]
  | [], hinv, _ => absurd rfl hinv.1
  | p :: rest, hinv, hhead => by
    have hpk : p.first.1.kind = .bottom := hhead p rfl
    have hpmem : p.first.1 ∈ S := (hinv.2.1 p List.mem_cons_self p.first List.mem_cons_self).1
    have hbet : penPivots.betterExtreme bstar p.first.1 = true := by
      simp [penPivots.betterExtreme, hbk, hpk, hbetter p.first.1 hpmem hpk]
    unfold penPivots.rewindPivots
    simp only [hbet, ↓reduceIte]
    cases rest with
    | nil =>
      simp [penPivots.linkPivot]
    | cons q earlier =>
      have hlink_none : penPivots.linkPivot edge (some q) bstar = none := by
        have hfilt : ((q.first :: q.laterRev).filter fun m => edge m.1 bstar) = [] := by
          rw [List.filter_eq_nil_iff]
          intro m hm
          have hmemS := (hinv.2.1 q (List.mem_cons_of_mem _ List.mem_cons_self) m hm).1
          simp [hno_in m.1 hmemS]
        simp [penPivots.linkPivot, hfilt]
      simp only [List.head?_cons, hlink_none]
      cases earlier with
      | nil =>
        exfalso
        obtain ⟨b, hb, hbot⟩ := hinv.2.2.2
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb
        subst hb
        have hpq := (List.isChain_cons_cons.mp hinv.2.2.1).1
        exact hpq (hpk.trans hbot.symm)
      | cons r0 earlier' =>
        obtain ⟨hpq, hqch⟩ := List.isChain_cons_cons.mp hinv.2.2.1
        obtain ⟨hqr, hrch⟩ := List.isChain_cons_cons.mp hqch
        have hinv_e : zz_stackInv S .bottom (r0 :: earlier') := by
          refine ⟨List.cons_ne_nil _ _, ?_, hrch, ?_⟩
          · intro c hc mem hmem
            exact hinv.2.1 c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)) mem hmem
          · obtain ⟨b, hb, hbot⟩ := hinv.2.2.2
            simp only [List.getLast?_cons_cons] at hb
            exact ⟨b, hb, hbot⟩
        have hr0k : r0.first.1.kind = .bottom := by
          cases h2 : q.first.1.kind <;> cases h3 : r0.first.1.kind <;> simp_all
        exact zz_rewindPivots_collapses_to_singleton hbk hno_in hbetter (r0 :: earlier') hinv_e
          (fun c hc => by simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; exact hr0k)
termination_by st => st.length

private theorem zz_penPivots_eq_singleton_of_last_erases (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy) (before : List (LocalFractal P)) (b0 bstar : LocalFractal P)
    (hscan : scanLocalFractals bars = b0 :: before ++ [bstar])
    (hb0k : b0.kind = .bottom) (hbk : bstar.kind = .bottom)
    (hbetter : ∀ m ∈ b0 :: before, m.kind = .bottom → bstar.extreme < m.extreme)
    (hno_in : ∀ m ∈ scanLocalFractals bars, ¬ ValidPenPair r bars m bstar)
    (hno_out : ∀ m ∈ scanLocalFractals bars, ¬ ValidPenPair r bars bstar m) :
    penPivots r bars tie = [bstar] := by
  set edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  set S := b0 :: before
  have hno_in_b : ∀ m ∈ S, edge m bstar = false := by
    intro m hm
    have hmem : m ∈ scanLocalFractals bars := by rw [hscan]; exact List.mem_append_left _ hm
    exact decide_eq_false (hno_in m hmem)
  have hinit : zz_stackInv S .bottom [⟨(b0, []), []⟩] := by
    refine ⟨List.cons_ne_nil _ _, ?_, List.isChain_singleton _, ⟨⟨(b0, []), []⟩, rfl, hb0k⟩⟩
    intro c hc mem hmem
    simp only [List.mem_singleton] at hc; subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    exact ⟨List.mem_cons_self, rfl⟩
  have hst_before : zz_stackInv S .bottom (S.foldl (penPivots.stepPivots edge) []) := by
    have hstep0 : S.foldl (penPivots.stepPivots edge) [] =
        before.foldl (penPivots.stepPivots edge) [⟨(b0, []), []⟩] := by
      simp [S, penPivots.stepPivots]
    rw [hstep0]
    exact foldl_stepPivots_zz_stackInv before (fun x hx => List.mem_cons_of_mem _ hx) _ hinit
  have hfold_eq : (scanLocalFractals bars).foldl (penPivots.stepPivots edge) [] = [⟨(bstar, []), []⟩] := by
    rw [hscan, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := S.foldl (penPivots.stepPivots edge) []
    cases hst : st with
    | nil => exact absurd hst hst_before.1
    | cons a rest =>
      rw [hst] at hst_before
      have ha_mem : a.first.1 ∈ S := (hst_before.2.1 a List.mem_cons_self a.first List.mem_cons_self).1
      have heq_false : penPivots.equalExtreme bstar a.first.1 = false := by
        simp only [penPivots.equalExtreme, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        cases hak : a.first.1.kind with
        | top => left; simp [hbk]
        | bottom => right; exact ne_of_lt (hbetter a.first.1 ha_mem hak)
      simp only [penPivots.stepPivots, heq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hkind : bstar.kind = a.first.1.kind
      · simp only [hkind, ↓reduceIte]
        have hak : a.first.1.kind = .bottom := hkind.symm.trans hbk
        have hrew := zz_rewindPivots_collapses_to_singleton hbk hno_in_b hbetter (a :: rest) hst_before
          (fun c hc => by simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; exact hak)
        simp [hrew]
      · simp only [hkind, ↓reduceIte]
        have hlink_none : penPivots.linkPivot edge (some a) bstar = none := by
          have hfilt : ((a.first :: a.laterRev).filter fun m => edge m.1 bstar) = [] := by
            rw [List.filter_eq_nil_iff]
            intro m hm
            have hmemS := (hst_before.2.1 a List.mem_cons_self m hm).1
            simp [hno_in_b m.1 hmemS]
          simp [penPivots.linkPivot, hfilt]
        simp only [hlink_none]
        cases rest with
        | nil =>
          exfalso
          obtain ⟨b, hb, hbot⟩ := hst_before.2.2.2
          simp only [List.getLast?_singleton, Option.some.injEq] at hb
          subst hb
          exact hkind (hbk.trans hbot.symm)
        | cons q rest' =>
          obtain ⟨haq, hqch⟩ := List.isChain_cons_cons.mp hst_before.2.2.1
          have hinv_r : zz_stackInv S .bottom (q :: rest') := by
            refine ⟨List.cons_ne_nil _ _, ?_, hqch, ?_⟩
            · intro c hc mem hmem
              exact hst_before.2.1 c (List.mem_cons_of_mem _ hc) mem hmem
            · obtain ⟨b, hb, hbot⟩ := hst_before.2.2.2
              simp only [List.getLast?_cons_cons] at hb
              exact ⟨b, hb, hbot⟩
          have hqk : q.first.1.kind = .bottom := by
            cases h1 : a.first.1.kind <;> cases h2 : q.first.1.kind <;> simp_all
          have hrew := zz_rewindPivots_collapses_to_singleton hbk hno_in_b hbetter (q :: rest') hinv_r
            (fun c hc => by simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; exact hqk)
          simp [hrew]
  -- 现在证明 penRepair tie edge allPivots none [bstar] = none
  have hrep_none : penPivots.penRepair tie edge (scanLocalFractals bars) none [bstar] = none := by
    have huniq_eq : ∀ x ∈ bstar :: scanLocalFractals bars,
        penPivots.equalExtreme x bstar = true → x = bstar := by
      intro x hx heq
      simp only [penPivots.equalExtreme, Bool.and_eq_true, decide_eq_true_eq] at heq
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · rw [hscan] at hx'
        rcases List.mem_append.mp hx' with hxS | hxB
        · exact absurd heq.2 (ne_of_gt (hbetter x hxS (heq.1.trans hbk)))
        · simpa using hxB
    have hprep : ((bstar :: scanLocalFractals bars).findSome? fun x =>
        if penPivots.equalExtreme x bstar = true then
          ((scanLocalFractals bars).find? (edge · x)).map (·, x)
        else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro x hx
      split_ifs with hc
      · have hxb : x = bstar := huniq_eq x hx hc
        rw [hxb]
        have hf : (scanLocalFractals bars).find? (edge · bstar) = none := by
          rw [List.find?_eq_none]
          intro y hy
          simp only [edge, decide_eq_true_eq]
          exact hno_in y hy
        simp [hf]
      · rfl
    have happ : ((bstar :: scanLocalFractals bars).findSome? fun x =>
        if penPivots.equalExtreme x bstar = true then
          ((scanLocalFractals bars).find? (edge x ·)).map (x, ·)
        else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro x hx
      split_ifs with hc
      · have hxb : x = bstar := huniq_eq x hx hc
        rw [hxb]
        have hf : (scanLocalFractals bars).find? (edge bstar ·) = none := by
          rw [List.find?_eq_none]
          intro y hy
          simp only [edge, decide_eq_true_eq]
          exact hno_out y hy
        simp [hf]
      · rfl
    have hpref : (scanLocalFractals bars).find? (fun x =>
        penPivots.preferPivot tie x bstar) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [Bool.not_eq_true, penPivots.preferPivot, Bool.or_eq_false_iff]
      constructor
      · simp only [penPivots.betterExtreme, Bool.and_eq_false_iff, decide_eq_false_iff_not, hbk,
          reduceCtorEq, ↓reduceIte]
        rw [hscan] at hx
        rcases List.mem_append.mp hx with hxS | hxB
        · by_cases hxk : x.kind = .bottom
          · right; exact not_lt.mpr (le_of_lt (hbetter x hxS hxk))
          · left; exact hxk
        · simp only [List.mem_singleton] at hxB; subst hxB; right; exact lt_irrefl _
      · simp only [Bool.and_eq_false_iff]
        by_cases heq : penPivots.equalExtreme x bstar = true
        · have hxb : x = bstar := huniq_eq x (List.mem_cons_of_mem _ hx) heq
          rw [hxb]
          right
          cases tie <;> simp
        · left; exact Bool.eq_false_iff.mpr heq
    unfold penPivots.penRepair
    simp only [List.head?_nil, Option.isNone_none, Option.all_none, Bool.and_true, ↓reduceIte,
      hprep, happ, hpref, Option.bind_none, penPivots.penRepair, Option.map_none]
  unfold penPivots
  dsimp only
  change penPivots.saturatePivots tie edge (scanLocalFractals bars)
    (2 * (scanLocalFractals bars).length ^ 2 + 1)
    (((scanLocalFractals bars).foldl (penPivots.stepPivots edge) []).head?.map
      (fun c => (c.first.1 :: c.first.2).reverse) |>.getD []) = [bstar]
  rw [hfold_eq]
  simp only [List.head?_cons, Option.map_some, List.reverse_singleton, Option.getD_some,
    penPivots.saturatePivots, hrep_none]

private def vsErase : List Nat := [2, 4, 3, 5, 3, 4, 2]

private theorem vsErase_valid : ValidZZ .up vsErase := by
  simp only [vsErase, ValidZZ]
  omega

private theorem vsErase_nat_nth_eval (cfg : SegRuleConfig) :
    (((segmentTrace cfg (zzNatPens .up vsErase vsErase_valid) 0).filter
      fun s => s.endedBy.isSome)[0]?).isSome = true := by
  cases cfg with
  | mk bc tp =>
    cases bc <;> cases tp <;> decide +kernel

private theorem vsErase_nat_clock_eval :
    (fm33ConfirmedWithClock (zzNatPens .up vsErase vsErase_valid) 0).map Prod.snd = [5] := by
  decide +kernel

private theorem zz_range_add2 (k c : Nat) :
    (List.range (k + 2)).map (fun t => c + t) =
      c :: (c + 1) :: (List.range k).map (fun t => c + 2 + t) := by
  rw [List.range_succ_eq_map, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
  congr 2
  apply List.map_congr_left
  intro t _
  omega

private theorem zz_isChain_drop_last {α : Type*} {R : α → α → Prop} {l : List α} {x : α}
    (h : (l ++ [x]).IsChain R) : l.IsChain R := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl2 =>
      simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem zz_scan_legUp (g : Nat → P) (hg : StrictMono g) (S : Nat) (hS : 4 ≤ S)
    (i a b : Nat) (ha : 1 ≤ a) (hab : a < b) (rest : List Nat) :
    scanFractalsFrom i
      (zzPtMergedFrom i ((zzLegUp S a b ++ b * S :: (b * S - 1) :: rest).map g)) =
      zzMkFrac g hg S hS (i + S - 1) .down b (Nat.le_trans ha (Nat.le_of_lt hab)) ::
      scanFractalsFrom (i + S)
        (zzPtMergedFrom (i + S) ((b * S :: (b * S - 1) :: rest).map g)) := by
  have hmul : 1 * S ≤ b * S := Nat.mul_le_mul_right S (by omega)
  have hsub1 : i + S - 1 + 1 = i + S := by omega
  have hsub2 : i + S - 1 + 2 = i + S + 1 := by omega
  simp only [List.map_append, List.map_cons]
  have hinc : ((zzLegUp S a b).map g ++ [g (b * S)]).IsChain (· < ·) := by
    have hc := zzLegUp_chain_lt S a b hS hab
    rw [← List.map_singleton, ← List.map_append, List.isChain_map]
    exact hc.imp fun _ _ h => hg h
  have hsc := zz_scan_strictUp_turn i ((zzLegUp S a b).map g) (by simp [zzLegUp])
    (g (b * S)) (g (b * S - 1)) (rest.map g) hinc (hg (by omega))
  rw [hsc]
  have hlen : ((zzLegUp S a b).map g).length = S := by simp [zzLegUp_length S a b hS]
  have hlast : ((zzLegUp S a b).map g).getLast (by simp [zzLegUp]) = g (b * S - 1) := by
    rw [List.getLast_map (by simp [zzLegUp]), zzLegUp_getLast]
  simp only [hlen, hlast, zzMkFrac, hsub1, hsub2]

private theorem zz_scan_legDown (g : Nat → P) (hg : StrictMono g) (S : Nat) (hS : 4 ≤ S)
    (i a b : Nat) (hb : 1 ≤ b) (hba : b < a) (rest : List Nat) :
    scanFractalsFrom i
      (zzPtMergedFrom i ((zzLegDown S a b ++ b * S :: (b * S + 1) :: rest).map g)) =
      zzMkFrac g hg S hS (i + S - 1) .up b hb ::
      scanFractalsFrom (i + S)
        (zzPtMergedFrom (i + S) ((b * S :: (b * S + 1) :: rest).map g)) := by
  have hsub1 : i + S - 1 + 1 = i + S := by omega
  have hsub2 : i + S - 1 + 2 = i + S + 1 := by omega
  simp only [List.map_append, List.map_cons]
  have hdec : ((zzLegDown S a b).map g ++ [g (b * S)]).IsChain (fun x y => y < x) := by
    have hc := zzLegDown_chain_gt S a b hS hba
    rw [← List.map_singleton, ← List.map_append, List.isChain_map]
    exact hc.imp fun _ _ h => hg h
  have hsc := zz_scan_strictDown_turn i ((zzLegDown S a b).map g) (by simp [zzLegDown])
    (g (b * S)) (g (b * S + 1)) (rest.map g) hdec (hg (by omega))
  rw [hsc]
  have hlen : ((zzLegDown S a b).map g).length = S := by simp [zzLegDown_length S a b hS]
  have hlast : ((zzLegDown S a b).map g).getLast (by simp [zzLegDown]) = g (b * S + 1) := by
    rw [List.getLast_map (by simp [zzLegDown]), zzLegDown_getLast]
  simp only [hlen, hlast, zzMkFrac, hsub1, hsub2]

private theorem zz_vsErase_vals_eq (S : Nat) :
    zzVals S .up vsErase =
      (2 * S + 1) :: (zzLegUp S 2 4 ++ zzLegDown S 4 3 ++ zzLegUp S 3 5 ++
        zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++ [2 * S, 2 * S + 1]) := by
  simp [vsErase, zzVals, zzBodyEnd, List.append_assoc]

private theorem zz_vsErase_vals_len (S : Nat) (hS : 4 ≤ S) :
    (zzVals S .up vsErase).length = 6 * S + 3 := by
  rw [zz_vsErase_vals_eq]
  simp [zzLegUp_length _ _ _ hS, zzLegDown_length _ _ _ hS]
  omega

private theorem zz_scan_vsErase_append (g : Nat → P) (hg : StrictMono g) (S : Nat) (hS : 4 ≤ S)
    (tail : List Nat) :
    scanLocalFractals (zzPtMergedFrom 0 ((zzVals S .up vsErase ++ tail).map g)) =
      zzExpectedFracs g hg S hS .up vsErase vsErase_valid ++
      scanFractalsFrom (6 * S + 1)
        (zzPtMergedFrom (6 * S + 1) ((2 * S :: (2 * S + 1) :: tail).map g)) := by
  rw [zz_vsErase_vals_eq]
  unfold scanLocalFractals
  obtain ⟨tl0, htl0⟩ := zzLegUp_head2 S 2 4 hS
  obtain ⟨tl1, htl1⟩ := zzLegDown_head2 S 4 3 hS
  obtain ⟨tl2, htl2⟩ := zzLegUp_head2 S 3 5 hS
  obtain ⟨tl3, htl3⟩ := zzLegDown_head2 S 5 3 hS
  obtain ⟨tl4, htl4⟩ := zzLegUp_head2 S 3 4 hS
  obtain ⟨tl5, htl5⟩ := zzLegDown_head2 S 4 2 hS
  have hstep0 :
      scanFractalsFrom 0 (zzPtMergedFrom 0 (((2 * S + 1) ::
        (zzLegUp S 2 4 ++ zzLegDown S 4 3 ++ zzLegUp S 3 5 ++
          zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++
          [2 * S, 2 * S + 1]) ++ tail).map g)) =
      zzMkFrac g hg S hS 0 .up 2 (by omega) ::
      scanFractalsFrom 1 (zzPtMergedFrom 1
        ((zzLegUp S 2 4 ++ zzLegDown S 4 3 ++ zzLegUp S 3 5 ++
          zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++
          2 * S :: (2 * S + 1) :: tail).map g)) := by
    simp only [List.cons_append, List.append_assoc, List.map_cons, htl0]
    rw [zz_scan_step_bottom 0 (g (2 * S + 1)) (g (2 * S)) (g (2 * S + 1)) _
      (hg (by omega)) (hg (by omega))]
    simp [zzMkFrac]
  rw [hstep0]
  have h1 := zz_scan_legUp g hg S hS 1 2 4 (by omega) (by omega)
    (tl1 ++ zzLegUp S 3 5 ++ zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++
      2 * S :: (2 * S + 1) :: tail)
  have h2 := zz_scan_legDown g hg S hS (1 + S) 4 3 (by omega) (by omega)
    (tl2 ++ zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++
      2 * S :: (2 * S + 1) :: tail)
  have h3 := zz_scan_legUp g hg S hS (1 + S + S) 3 5 (by omega) (by omega)
    (tl3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++ 2 * S :: (2 * S + 1) :: tail)
  have h4 := zz_scan_legDown g hg S hS (1 + S + S + S) 5 3 (by omega) (by omega)
    (tl4 ++ zzLegDown S 4 2 ++ 2 * S :: (2 * S + 1) :: tail)
  have h5 := zz_scan_legUp g hg S hS (1 + S + S + S + S) 3 4 (by omega) (by omega)
    (tl5 ++ 2 * S :: (2 * S + 1) :: tail)
  have h6 := zz_scan_legDown g hg S hS (1 + S + S + S + S + S) 4 2 (by omega) (by omega) tail
  have hrewrite :
      zzLegUp S 2 4 ++ zzLegDown S 4 3 ++ zzLegUp S 3 5 ++
        zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++
        2 * S :: (2 * S + 1) :: tail =
      zzLegUp S 2 4 ++ 4 * S :: (4 * S - 1) ::
        (tl1 ++ zzLegUp S 3 5 ++ zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++
          2 * S :: (2 * S + 1) :: tail) := by
    simp [htl1, List.append_assoc]
  rw [hrewrite, h1]
  have hr2 :
      4 * S :: (4 * S - 1) :: (tl1 ++ zzLegUp S 3 5 ++ zzLegDown S 5 3 ++ zzLegUp S 3 4 ++
        zzLegDown S 4 2 ++ 2 * S :: (2 * S + 1) :: tail) =
      zzLegDown S 4 3 ++ 3 * S :: (3 * S + 1) ::
        (tl2 ++ zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++
          2 * S :: (2 * S + 1) :: tail) := by
    simp [htl1, htl2, List.append_assoc]
  rw [hr2, h2]
  have hr3 :
      3 * S :: (3 * S + 1) :: (tl2 ++ zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++
        2 * S :: (2 * S + 1) :: tail) =
      zzLegUp S 3 5 ++ 5 * S :: (5 * S - 1) ::
        (tl3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++ 2 * S :: (2 * S + 1) :: tail) := by
    simp [htl2, htl3, List.append_assoc]
  rw [hr3, h3]
  have hr4 :
      5 * S :: (5 * S - 1) :: (tl3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++
        2 * S :: (2 * S + 1) :: tail) =
      zzLegDown S 5 3 ++ 3 * S :: (3 * S + 1) ::
        (tl4 ++ zzLegDown S 4 2 ++ 2 * S :: (2 * S + 1) :: tail) := by
    simp [htl3, htl4, List.append_assoc]
  rw [hr4, h4]
  have hr5 :
      3 * S :: (3 * S + 1) :: (tl4 ++ zzLegDown S 4 2 ++ 2 * S :: (2 * S + 1) :: tail) =
      zzLegUp S 3 4 ++ 4 * S :: (4 * S - 1) :: (tl5 ++ 2 * S :: (2 * S + 1) :: tail) := by
    simp [htl4, htl5, List.append_assoc]
  rw [hr5, h5]
  have hr6 :
      4 * S :: (4 * S - 1) :: (tl5 ++ 2 * S :: (2 * S + 1) :: tail) =
      zzLegDown S 4 2 ++ 2 * S :: (2 * S + 1) :: tail := by
    simp [htl5]
  rw [hr6, h6]
  have h6s : 1 + S + S + S + S + S + S = 6 * S + 1 := by omega
  simp only [zzExpectedFracs, vsErase, zzExpectedTail, List.cons_append, List.nil_append, h6s]

private theorem zz_vsErase_append_adj_ne (S : Nat) (hS : 4 ≤ S) (tail : List Nat)
    (htail : (2 * S :: (2 * S + 1) :: tail).IsChain (· ≠ ·)) :
    (zzVals S .up vsErase ++ tail).IsChain (· ≠ ·) := by
  have hpre := zzVals_adj_ne S hS .up vsErase vsErase_valid
  rw [zz_vsErase_vals_eq] at hpre ⊢
  set u := (2 * S + 1) :: (zzLegUp S 2 4 ++ zzLegDown S 4 3 ++ zzLegUp S 3 5 ++
    zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2)
  have hpre' : (u ++ [2 * S]).IsChain (· ≠ ·) := by
    have hsplit : u ++ [2 * S, 2 * S + 1] =
        (2 * S + 1) :: (zzLegUp S 2 4 ++ zzLegDown S 4 3 ++ zzLegUp S 3 5 ++
          zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++ [2 * S, 2 * S + 1]) := by
      simp [u, List.append_assoc]
    rw [← hsplit] at hpre
    have h2 : ((u ++ [2 * S]) ++ [2 * S + 1]).IsChain (· ≠ ·) := by simpa [List.append_assoc] using hpre
    exact zz_isChain_drop_last h2
  have hgoal : (2 * S + 1) :: (zzLegUp S 2 4 ++ zzLegDown S 4 3 ++ zzLegUp S 3 5 ++
      zzLegDown S 5 3 ++ zzLegUp S 3 4 ++ zzLegDown S 4 2 ++ [2 * S, 2 * S + 1]) ++ tail =
      u ++ 2 * S :: (2 * S + 1) :: tail := by
    simp [u, List.append_assoc]
  rw [hgoal]
  exact zz_isChain_append_overlap hpre' htail

private theorem zz_mem_drop_take_of_index {α : Type*} (l : List α) (a b idx : Nat)
    (hlo : a ≤ idx) (hhi : idx ≤ b) (hlt : idx < l.length) :
    l[idx]'hlt ∈ (l.drop a).take (b - a + 1) := by
  have h1 : idx - a < ((l.drop a).take (b - a + 1)).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have h2 : ((l.drop a).take (b - a + 1))[idx - a]'h1 = l[idx]'hlt := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [← h2]
  exact List.getElem_mem h1

private theorem zz_ptMergedFrom_getElem (i : Nat) (xs : List P) {idx : Nat}
    (hidx : idx < xs.length) :
    (zzPtMergedFrom i xs)[idx]'(by rw [zzPtMergedFrom_length]; exact hidx) =
      zzPtMerged (xs[idx]'hidx) (i + idx) := by
  induction xs generalizing i idx with
  | nil => simp at hidx
  | cons a tl ih =>
    cases idx with
    | zero => simp [zzPtMergedFrom]
    | succ j =>
      simp only [zzPtMergedFrom, List.getElem_cons_succ, ih (i + 1) (by simpa using hidx)]
      congr 1; omega

private theorem zz_connectPivots_length_six (f0 f1 f2 f3 f4 f5 f6 : LocalFractal P)
    (h01 : f0.kind ≠ f1.kind ∧ f0.first + 3 ≤ f1.first)
    (h12 : f1.kind ≠ f2.kind ∧ f1.first + 3 ≤ f2.first)
    (h23 : f2.kind ≠ f3.kind ∧ f2.first + 3 ≤ f3.first)
    (h34 : f3.kind ≠ f4.kind ∧ f3.first + 3 ≤ f4.first)
    (h45 : f4.kind ≠ f5.kind ∧ f4.first + 3 ≤ f5.first)
    (h56 : f5.kind ≠ f6.kind ∧ f5.first + 3 ≤ f6.first) :
    ∃ q, (connectPivots ⟨f0, none, by simp⟩ [f1, f2, f3, f4, f5, f6])[5]? = some q ∧
      q.stop.pivot = f6 := by
  simp only [connectPivots, dite_eq_left h01, dite_eq_left h12, dite_eq_left h23,
    dite_eq_left h34, dite_eq_left h45, dite_eq_left h56]
  exact ⟨_, rfl, rfl⟩

private def zzEraseRamp (S k : Nat) : List Nat :=
  (List.range k).map fun t => 2 * S + 2 + t

private def zzErasePref (S k : Nat) : List Nat :=
  zzVals S .up vsErase ++ zzEraseRamp S k

private def zzEraseFull (S k : Nat) : List Nat :=
  zzErasePref S k ++ [5 * S + k + 3, 0, 1]

private theorem zzErasePref_length (S k : Nat) (hS : 4 ≤ S) :
    (zzErasePref S k).length = 6 * S + 3 + k := by
  simp [zzErasePref, zzEraseRamp, zz_vsErase_vals_len S hS]

private theorem zzEraseFull_length (S k : Nat) (hS : 4 ≤ S) :
    (zzEraseFull S k).length = 6 * S + 6 + k := by
  simp [zzEraseFull, zzErasePref_length S k hS]; omega

private theorem zzEraseFull_getElem_H (S k : Nat) (hS : 4 ≤ S) :
    (zzEraseFull S k)[6 * S + 3 + k]'(by rw [zzEraseFull_length S k hS]; omega) =
      5 * S + k + 3 := by
  have hidx : 6 * S + 3 + k = (zzErasePref S k).length := (zzErasePref_length S k hS).symm
  simp only [zzEraseFull, List.getElem_append_right (Nat.le_of_eq hidx.symm)]
  simp [hidx]

private theorem zz_erasure_full_nil (g : Nat → P) (hg : StrictMono g)
    (r : PenRule) (S k : Nat) (hS4 : 4 ≤ S) (tie' : PenTiePolicy) :
    parsePens r (zzPtMergedFrom 0 ((zzEraseFull S k).map g)) tie' = [] := by
  set H : Nat := 5 * S + k + 3
  set bars := zzPtMergedFrom 0 ((zzEraseFull S k).map g)
  have hfull_len : (zzEraseFull S k).length = 6 * S + 6 + k := zzEraseFull_length S k hS4
  have hbars_len : bars.length = 6 * S + 6 + k := by
    simp [bars, zzPtMergedFrom_length, hfull_len]
  have hramp_lt_H : ((2 * S :: (2 * S + 1) :: zzEraseRamp S k) ++ [H]).IsChain (· < ·) := by
    rw [zzEraseRamp, ← zz_range_add2 k (2 * S)]
    exact isChain_range_add (k + 2) (2 * S) H (by omega)
  let uRamp : List Nat := 2 * S :: (2 * S + 1) :: zzEraseRamp S k
  have hu_len : uRamp.length = k + 2 := by simp [uRamp, zzEraseRamp]
  have hu_ne : (uRamp.map g) ≠ [] := by simp [uRamp]
  have hinc_u : (uRamp.map g ++ [g H]).IsChain (· < ·) := by
    rw [← List.map_singleton, ← List.map_append, List.isChain_map]
    exact hramp_lt_H.imp fun _ _ h => hg h
  set tstar : LocalFractal P :=
    ⟨6 * S + 2 + k,
      zzPtMerged ((uRamp.map g).getLast hu_ne) (6 * S + 2 + k),
      zzPtMerged (g H) (6 * S + 3 + k),
      zzPtMerged (g 0) (6 * S + 4 + k),
      .top, zz_classify_top (zz_getLast_rel_of_chain hu_ne hinc_u) (hg (by omega))⟩
  set bstar : LocalFractal P :=
    ⟨6 * S + 3 + k,
      zzPtMerged (g H) (6 * S + 3 + k),
      zzPtMerged (g 0) (6 * S + 4 + k),
      zzPtMerged (g 1) (6 * S + 5 + k),
      .bottom, zz_classify_bottom (hg (by omega)) (hg (by omega))⟩
  have hscan_tail :
      scanFractalsFrom (6 * S + 1)
        (zzPtMergedFrom (6 * S + 1)
          ((2 * S :: (2 * S + 1) :: (zzEraseRamp S k ++ [H, 0, 1])).map g)) =
      [tstar, bstar] := by
    have hsplit : (2 * S :: (2 * S + 1) :: (zzEraseRamp S k ++ [H, 0, 1])).map g =
        uRamp.map g ++ g H :: g 0 :: [g 1] := by
      simp [uRamp, List.map_append]
    rw [hsplit]
    rw [zz_scan_strictUp_turn (6 * S + 1) (uRamp.map g) hu_ne (g H) (g 0) [g 1] hinc_u (hg (by omega))]
    have hlen_m : (uRamp.map g).length = k + 2 := by simp [hu_len]
    have ha1 : 6 * S + 1 + (k + 2) - 1 = 6 * S + 2 + k := by omega
    have ha2 : 6 * S + 1 + (k + 2) = 6 * S + 3 + k := by omega
    have ha3 : 6 * S + 3 + k + 1 = 6 * S + 4 + k := by omega
    have ha4 : 6 * S + 3 + k + 2 = 6 * S + 5 + k := by omega
    rw [hlen_m, ha1, ha2]
    rw [zz_scan_step_bottom (6 * S + 3 + k) (g H) (g 0) (g 1) [] (hg (by omega)) (hg (by omega))]
    simp only [ha3, ha4, zzPtMergedFrom, scanFractalsFrom, tstar, bstar]
  have hscan_full : scanLocalFractals bars =
      zzMkFrac g hg S hS4 0 .up 2 (by omega) ::
        (zzExpectedTail g hg S hS4 1 .up vsErase vsErase_valid ++ [tstar]) ++ [bstar] := by
    have heq : zzEraseFull S k = zzVals S .up vsErase ++ (zzEraseRamp S k ++ [H, 0, 1]) := by
      simp [zzEraseFull, zzErasePref, H, List.append_assoc]
    show scanLocalFractals (zzPtMergedFrom 0 ((zzEraseFull S k).map g)) = _
    rw [heq, zz_scan_vsErase_append g hg S hS4 (zzEraseRamp S k ++ [H, 0, 1]), hscan_tail]
    simp [zzExpectedFracs, vsErase, List.append_assoc]
  have hbetter : ∀ m ∈ zzMkFrac g hg S hS4 0 .up 2 (by omega) ::
      (zzExpectedTail g hg S hS4 1 .up vsErase vsErase_valid ++ [tstar]),
      m.kind = .bottom → bstar.extreme < m.extreme := by
    intro m hm hmk
    simp only [vsErase, zzExpectedTail, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg (by omega)
    · simp [zzMkFrac] at hmk
    · exact hg (by omega)
    · simp [zzMkFrac] at hmk
    · exact hg (by omega)
    · simp [zzMkFrac] at hmk
    · exact hg (by omega)
    · simp [tstar] at hmk
  have hidx_lt_v : 6 * S + 3 + k < ((zzEraseFull S k).map g).length := by
    rw [List.length_map, hfull_len]; omega
  have hidx_lt_b : 6 * S + 3 + k < bars.length := by rw [hbars_len]; omega
  have hbars_at_H : bars[6 * S + 3 + k]'hidx_lt_b = zzPtMerged (g H) (6 * S + 3 + k) := by
    have h1 := zz_ptMergedFrom_getElem 0 ((zzEraseFull S k).map g) hidx_lt_v
    have h2 : ((zzEraseFull S k).map g)[6 * S + 3 + k]'hidx_lt_v = g H := by
      rw [List.getElem_map, zzEraseFull_getElem_H S k hS4]
    simpa [bars, h2] using h1
  have hno_in_top : ∀ (m : LocalFractal P) (v : Nat),
      m.extreme = g (v * S) → v ≤ 5 → m.center ≤ 6 * S + 3 + k →
      ¬ ValidPenPair r bars m bstar := by
    intro m v hmext hv5 hmcen hvp
    have hall := List.all_eq_true.mp hvp.2.2.2.2.2.2
    have hmemH : bars[6 * S + 3 + k]'hidx_lt_b ∈
        (bars.drop m.center).take (bstar.center - m.center + 1) :=
      zz_mem_drop_take_of_index bars m.center bstar.center (6 * S + 3 + k) hmcen
        (by simp [bstar, LocalFractal.center]) hidx_lt_b
    have hcond := hall _ hmemH
    rw [hbars_at_H] at hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hhi : g H ≤ max m.extreme bstar.extreme := hcond.2
    have hbext : bstar.extreme = g 0 := rfl
    rw [hmext, hbext, max_eq_left (hg.monotone (by omega))] at hhi
    have hltH : v * S < H := by
      have hvS : v * S ≤ 5 * S := Nat.mul_le_mul_right S hv5
      omega
    exact not_le_of_gt (hg hltH) hhi
  have hno_in : ∀ m ∈ scanLocalFractals bars, ¬ ValidPenPair r bars m bstar := by
    intro m hm
    rw [hscan_full] at hm
    simp only [vsErase, zzExpectedTail, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hvp; exact hvp.1 rfl
    · exact hno_in_top _ 4 rfl (by omega) (by simp [zzMkFrac, LocalFractal.center]; omega)
    · intro hvp; exact hvp.1 rfl
    · exact hno_in_top _ 5 rfl (by omega) (by simp [zzMkFrac, LocalFractal.center]; omega)
    · intro hvp; exact hvp.1 rfl
    · exact hno_in_top _ 4 rfl (by omega) (by simp [zzMkFrac, LocalFractal.center]; omega)
    · intro hvp; exact hvp.1 rfl
    · intro hvp; have := hvp.2.1; simp [tstar, bstar] at this; omega
    · intro hvp; exact hvp.1 rfl
  have hno_out : ∀ m ∈ scanLocalFractals bars, ¬ ValidPenPair r bars bstar m := by
    intro m hm hvp
    have hsep := hvp.2.1
    rw [hscan_full] at hm
    simp only [vsErase, zzExpectedTail, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [zzMkFrac, tstar, bstar] at hsep; omega)
  have hpiv_full := zz_penPivots_eq_singleton_of_last_erases r bars tie'
    (zzExpectedTail g hg S hS4 1 .up vsErase vsErase_valid ++ [tstar])
    (zzMkFrac g hg S hS4 0 .up 2 (by omega)) bstar hscan_full rfl rfl hbetter hno_in hno_out
  unfold parsePens
  rw [hpiv_full]
  rfl

private theorem zz_erasure_master (g : Nat → P) (hg : StrictMono g)
    (cfg : SegRuleConfig) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (rawFull : History (Bar P)) (mFull : History (MergedBar P)) (i d : Nat),
      IsInclusionFree mFull ∧
      klineNormalize policy rawFull = mFull ∧
      klineNormalize policy (rawFull.take (i + d + 1)) = mFull.take (i + d + 1) ∧
      k ≤ d ∧ i + d < mFull.length ∧ rawFull.length = mFull.length ∧
      (fm33MergedConfirmedNth cfg r tie 0 (mFull.take (i + d + 1)) 0).isSome = true ∧
      (fm33MergedConfirmedAtClock r tie 0 (mFull.take (i + d + 1)) i ≠ []) ∧
      (fm33RawConfirmedAtClockEnd policy r tie 0 (rawFull.take (i + d + 1)) i ≠ []) ∧
      (∀ tie', parsePens r mFull tie' = []) := by
  let S := r.minMergedSpan + r.minRawSpan + 4
  have hS : r.minMergedSpan + r.minRawSpan + 4 ≤ S := le_rfl
  have hS4 : 4 ≤ S := by omega
  let rawFull : List (Bar P) := ((zzEraseFull S k).map g).map zzPtBar
  let mFull : List (MergedBar P) := zzPtMergedFrom 0 ((zzEraseFull S k).map g)
  let i : Nat := 6 * S + 1
  let d : Nat := k + 1
  have hpref_len : (zzErasePref S k).length = i + d + 1 := by
    rw [zzErasePref_length S k hS4]; omega
  have hfull_len : (zzEraseFull S k).length = i + d + 4 := by
    rw [zzEraseFull_length S k hS4]; omega
  have htake_vals : (zzEraseFull S k).take (i + d + 1) = zzErasePref S k := by
    simp [zzEraseFull, ← hpref_len]
  have hramp_lt_H : ((2 * S :: (2 * S + 1) :: zzEraseRamp S k) ++ [5 * S + k + 3]).IsChain (· < ·) := by
    rw [zzEraseRamp, ← zz_range_add2 k (2 * S)]
    exact isChain_range_add (k + 2) (2 * S) (5 * S + k + 3) (by omega)
  have hramp_lt : (2 * S :: (2 * S + 1) :: zzEraseRamp S k).IsChain (· < ·) :=
    zz_isChain_drop_last hramp_lt_H
  have hpref_ne_nat : (zzErasePref S k).IsChain (· ≠ ·) :=
    zz_vsErase_append_adj_ne S hS4 (zzEraseRamp S k) (hramp_lt.imp fun _ _ h => Nat.ne_of_lt h)
  have hfull_ne_nat : (zzEraseFull S k).IsChain (· ≠ ·) := by
    have htail_ne : (2 * S :: (2 * S + 1) :: (zzEraseRamp S k ++ [5 * S + k + 3, 0, 1])).IsChain (· ≠ ·) := by
      have h1 : ((2 * S :: (2 * S + 1) :: zzEraseRamp S k) ++ [5 * S + k + 3]).IsChain (· ≠ ·) :=
        hramp_lt_H.imp fun _ _ h => Nat.ne_of_lt h
      have h2 : ([5 * S + k + 3, 0, 1] : List Nat).IsChain (· ≠ ·) := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        omega
      simpa [List.append_assoc] using zz_isChain_append_overlap h1 h2
    have heq : zzEraseFull S k = zzVals S .up vsErase ++ (zzEraseRamp S k ++ [5 * S + k + 3, 0, 1]) := by
      simp [zzEraseFull, zzErasePref, List.append_assoc]
    rw [heq]
    exact zz_vsErase_append_adj_ne S hS4 (zzEraseRamp S k ++ [5 * S + k + 3, 0, 1]) htail_ne
  have hpref_ne : ((zzErasePref S k).map g).IsChain (· ≠ ·) := by
    rw [List.isChain_map]; exact hpref_ne_nat.imp fun _ _ h => hg.injective.ne h
  have hfull_ne : ((zzEraseFull S k).map g).IsChain (· ≠ ·) := by
    rw [List.isChain_map]; exact hfull_ne_nat.imp fun _ _ h => hg.injective.ne h
  have hfree_full : IsInclusionFree mFull := zzPtMergedFrom_isInclusionFree 0 _ hfull_ne
  have hkn_full : klineNormalize policy rawFull = mFull := zz_klineNormalize_eq policy _ hfull_ne
  have htake_m : mFull.take (i + d + 1) = zzPtMergedFrom 0 ((zzErasePref S k).map g) := by
    simp only [mFull, zzPtMergedFrom_take, ← List.map_take, htake_vals]
  have htake_r : rawFull.take (i + d + 1) = ((zzErasePref S k).map g).map zzPtBar := by
    simp only [rawFull, ← List.map_take, htake_vals]
  have hkn_pref : klineNormalize policy (rawFull.take (i + d + 1)) = mFull.take (i + d + 1) := by
    rw [htake_r, htake_m]
    exact zz_klineNormalize_eq policy _ hpref_ne
  have hfree_pref : IsInclusionFree (zzPtMergedFrom 0 ((zzErasePref S k).map g)) :=
    zzPtMergedFrom_isInclusionFree 0 _ hpref_ne
  have hscan_pref : scanLocalFractals (zzPtMergedFrom 0 ((zzErasePref S k).map g)) =
      zzExpectedFracs g hg S hS4 .up vsErase vsErase_valid := by
    change scanLocalFractals (zzPtMergedFrom 0 ((zzVals S .up vsErase ++ zzEraseRamp S k).map g)) = _
    rw [zz_scan_vsErase_append g hg S hS4 (zzEraseRamp S k)]
    have hnil : scanFractalsFrom (6 * S + 1)
        (zzPtMergedFrom (6 * S + 1) ((2 * S :: (2 * S + 1) :: zzEraseRamp S k).map g)) = [] := by
      apply zz_scan_strictUp_nil
      rw [List.isChain_map]
      exact hramp_lt.imp fun _ _ h => hg h
    rw [hnil, List.append_nil]
  have hvp_pref : (zzExpectedFracs g hg S hS4 .up vsErase vsErase_valid).IsChain
      (ValidPenPair r (zzPtMergedFrom 0 ((zzErasePref S k).map g))) := by
    have h0 := zz_validPenPair_bodyEnd g hg r S hS [2 * S + 1] (zzEraseRamp S k) (by simp)
      .up 2 4 [3, 5, 3, 4, 2] vsErase_valid
    simpa [zzExpectedFracs, zzErasePref, zzVals, vsErase, List.append_assoc] using h0
  have hpiv_pref : penPivots r (zzPtMergedFrom 0 ((zzErasePref S k).map g)) tie =
      zzExpectedFracs g hg S hS4 .up vsErase vsErase_valid := by
    rw [← hscan_pref]
    exact (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r _
      hfree_pref (by rw [hscan_pref]; exact hvp_pref)).2.2.2 tie
  let f : OrderEmb Nat P := embNat (fun n => g (n * S))
    (fun x y hxy => hg (Nat.mul_lt_mul_of_pos_right hxy (by omega)))
  have hrel_pref : List.Forall₂ (PenOrderRel f)
      (zzNatPens .up vsErase vsErase_valid)
      (parsePens r (zzPtMergedFrom 0 ((zzErasePref S k).map g)) tie) := by
    unfold parsePens
    rw [hpiv_pref]
    unfold zzNatPens zzNatFracs zzExpectedFracs vsErase
    dsimp only
    have hsep1 := zzNatTail_sep 0 .up 2 4 [3, 5, 3, 4, 2] vsErase_valid
    have hsep2 : (zzExpectedFracs g hg S hS4 .up vsErase vsErase_valid).IsChain
        (fun x y => x.kind ≠ y.kind ∧ x.first + 3 ≤ y.first) :=
      hvp_pref.imp fun _ _ h => ⟨h.1, h.2.1⟩
    have ha_rel : (zzNatFrac 0 .up 2 (zzHeadGe1 .up 2 4 [3, 5, 3, 4, 2] vsErase_valid)).kind =
        (zzMkFrac g hg S hS4 0 .up 2 (zzHeadGe1 .up 2 4 [3, 5, 3, 4, 2] vsErase_valid)).kind ∧
        f.apply (zzNatFrac 0 .up 2 (zzHeadGe1 .up 2 4 [3, 5, 3, 4, 2] vsErase_valid)).extreme =
        (zzMkFrac g hg S hS4 0 .up 2 (zzHeadGe1 .up 2 4 [3, 5, 3, 4, 2] vsErase_valid)).extreme := by
      simp [zzNatFrac, zzMkFrac, LocalFractal.extreme, zzPtMerged, MergedBar.singleton,
        zzPtBar, f, embNat, OrderEmb.strict]
    exact zz_connectPivots_orderRel f _ _ _ _ ha_rel
      (zzExpectedTail_rel g hg S hS4 0 1 .up vsErase vsErase_valid) hsep1 hsep2
  have hch1 : (zzNatPens .up vsErase vsErase_valid).IsChain penLinks :=
    zzNatPens_isChain .up 2 4 [3, 5, 3, 4, 2] vsErase_valid
  have hch2 := parsePens_isChain_links r (zzPtMergedFrom 0 ((zzErasePref S k).map g)) tie
  have hnth_pref : (fm33MergedConfirmedNth cfg r tie 0 (mFull.take (i + d + 1)) 0).isSome = true := by
    rw [htake_m]
    unfold fm33MergedConfirmedNth
    have htr := segmentTrace_orderRel f cfg 0 hch1 hch2 hrel_pref
    have hfilt := forall₂_filter_seg_isSome f htr
    have hev := vsErase_nat_nth_eval cfg
    cases h0 : ((segmentTrace cfg (zzNatPens .up vsErase vsErase_valid) 0).filter
        fun s => s.endedBy.isSome)[0]? with
    | none => simp [h0] at hev
    | some s0 =>
      obtain ⟨s1, hs1, _⟩ := forall₂_getElem?_some hfilt h0
      simp [hs1]
  have hpen5 : ∃ q, (parsePens r (zzPtMergedFrom 0 ((zzErasePref S k).map g)) tie)[5]? = some q ∧
      q.stop.pivot.center = i ∧ q.stop.pivot.middle.source.last = i := by
    unfold parsePens
    rw [hpiv_pref]
    have hvp_sep : (zzExpectedFracs g hg S hS4 .up vsErase vsErase_valid).IsChain
        (fun x y => x.kind ≠ y.kind ∧ x.first + 3 ≤ y.first) :=
      hvp_pref.imp fun _ _ h => ⟨h.1, h.2.1⟩
    simp only [zzExpectedFracs, vsErase, zzExpectedTail, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at hvp_sep
    obtain ⟨h01, h12, h23, h34, h45, h56⟩ := hvp_sep
    simp only [zzExpectedFracs, vsErase, zzExpectedTail]
    obtain ⟨q, hq, hqp⟩ := zz_connectPivots_length_six _ _ _ _ _ _ _ h01 h12 h23 h34 h45 h56
    refine ⟨q, hq, ?_, ?_⟩
    · rw [hqp]; simp [zzMkFrac, LocalFractal.center, i]; omega
    · rw [hqp]; simp [zzMkFrac, zzPtMerged, MergedBar.singleton, i]; omega
  have hclk_pref_m : fm33MergedConfirmedAtClock r tie 0 (mFull.take (i + d + 1)) i ≠ [] := by
    rw [htake_m]
    unfold fm33MergedConfirmedAtClock
    have hclk : List.Forall₂ (fun x y => SegOrderRel f x.1 y.1 ∧ x.2 = y.2)
        (fm33ConfirmedWithClock (zzNatPens .up vsErase vsErase_valid) 0)
        (fm33ConfirmedWithClock (parsePens r (zzPtMergedFrom 0 ((zzErasePref S k).map g)) tie) 0) :=
      fm33ConfirmedWithClock_orderRel f 0 hch1 hch2 hrel_pref
    have hev := vsErase_nat_clock_eval
    cases hcl : fm33ConfirmedWithClock (zzNatPens .up vsErase vsErase_valid) 0 with
    | nil => simp [hcl] at hev
    | cons p0 ps0 =>
      rw [hcl] at hev hclk
      simp only [List.map_cons, List.cons.injEq] at hev
      obtain ⟨p1, ps1, hr1, _, heq1⟩ := List.forall₂_cons_left_iff.mp hclk
      dsimp only
      rw [heq1]
      obtain ⟨q, hq, hqcen, _⟩ := hpen5
      have hp12 : p1.2 = 5 := by rw [← hr1.2, hev.1]
      intro hempty
      have hmem : p1 ∈ (p1 :: ps1).filter (fun (_, cIdx) =>
          match (parsePens r (zzPtMergedFrom 0 ((zzErasePref S k).map g)) tie)[cIdx]? with
          | some q => q.stop.pivot.center == i
          | none => false) := by
        rw [List.mem_filter]
        exact ⟨List.mem_cons_self, by simp [hp12, hq, hqcen]⟩
      have hmap_mem : p1.1 ∈ ((p1 :: ps1).filter (fun (_, cIdx) =>
          match (parsePens r (zzPtMergedFrom 0 ((zzErasePref S k).map g)) tie)[cIdx]? with
          | some q => q.stop.pivot.center == i
          | none => false)).map Prod.fst := List.mem_map_of_mem hmem
      rw [hempty] at hmap_mem
      simp at hmap_mem
  have hclk_pref_r : fm33RawConfirmedAtClockEnd policy r tie 0 (rawFull.take (i + d + 1)) i ≠ [] := by
    unfold fm33RawConfirmedAtClockEnd
    rw [hkn_pref, htake_m]
    have hclk : List.Forall₂ (fun x y => SegOrderRel f x.1 y.1 ∧ x.2 = y.2)
        (fm33ConfirmedWithClock (zzNatPens .up vsErase vsErase_valid) 0)
        (fm33ConfirmedWithClock (parsePens r (zzPtMergedFrom 0 ((zzErasePref S k).map g)) tie) 0) :=
      fm33ConfirmedWithClock_orderRel f 0 hch1 hch2 hrel_pref
    have hev := vsErase_nat_clock_eval
    cases hcl : fm33ConfirmedWithClock (zzNatPens .up vsErase vsErase_valid) 0 with
    | nil => simp [hcl] at hev
    | cons p0 ps0 =>
      rw [hcl] at hev hclk
      simp only [List.map_cons, List.cons.injEq] at hev
      obtain ⟨p1, ps1, hr1, _, heq1⟩ := List.forall₂_cons_left_iff.mp hclk
      dsimp only
      rw [heq1]
      obtain ⟨q, hq, _, hqsrc⟩ := hpen5
      have hp12 : p1.2 = 5 := by rw [← hr1.2, hev.1]
      intro hempty
      have hmem : p1 ∈ (p1 :: ps1).filter (fun (_, cIdx) =>
          match (parsePens r (zzPtMergedFrom 0 ((zzErasePref S k).map g)) tie)[cIdx]? with
          | some q => q.stop.pivot.middle.source.last == i
          | none => false) := by
        rw [List.mem_filter]
        exact ⟨List.mem_cons_self, by simp [hp12, hq, hqsrc]⟩
      have hmap_mem : p1.1 ∈ ((p1 :: ps1).filter (fun (_, cIdx) =>
          match (parsePens r (zzPtMergedFrom 0 ((zzErasePref S k).map g)) tie)[cIdx]? with
          | some q => q.stop.pivot.middle.source.last == i
          | none => false)).map Prod.fst := List.mem_map_of_mem hmem
      rw [hempty] at hmap_mem
      simp at hmap_mem
  have hfull_erased : ∀ tie', parsePens r mFull tie' = [] :=
    fun tie' => zz_erasure_full_nil g hg r S k hS4 tie'
  refine ⟨rawFull, mFull, i, d, hfree_full, hkn_full, hkn_pref, by omega, ?_, ?_,
    hnth_pref, hclk_pref_m, hclk_pref_r, hfull_erased⟩
  · rw [zzPtMergedFrom_length, List.length_map, hfull_len]; omega
  · simp [rawFull, mFull, zzPtMergedFrom_length]

private theorem zz_delayedCausal_mono {A B : Type*} {F : History A → Nat → B} {k d : Nat}
    (hdc : DelayedCausal F k) (hkd : k ≤ d) : DelayedCausal F d := by
  intro h i hi
  have h1 := hdc (h.take (i + d + 1)) i (by simp; omega)
  rw [List.take_take, Nat.min_eq_left (by omega)] at h1
  exact h1.symm.trans (hdc h i (by omega))

private theorem zz_segmentTrace_nil (cfg : SegRuleConfig) (start : Nat) :
    segmentTrace (P := P) cfg [] start = [] := by
  unfold segmentTrace
  by_cases h : cfg = .main <;> simp [h, segmentTrace.walkMain, segmentTrace.walk]

private theorem zz_confirmedWithClock_nil (start : Nat) :
    fm33ConfirmedWithClock (P := P) [] start = [] := by
  simp [fm33ConfirmedWithClock, fm33ConfirmedWithClock.go]

end ErasurePipeline

public section

/-- 合并 K 线级延迟后撤销族：若价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`），则对任意线段配置 `cfg`、笔规则 `r`、
破平策略 `tie` 与自然数 `k`，存在无包含合并 K 线历史 `h`、合并下标 `i` 与满足 `k ≤ d` 且 `i + d < h.length` 的延迟 `d`，
使前缀 `h.take (i + d + 1)` 上通用配置读数 `fm33MergedConfirmedNth cfg r tie 0 _ 0` 为 `some` 且主配置时钟读数 `fm33MergedConfirmedAtClock r tie 0 _ i` 非空，
而整列 `h` 上 `parsePens r h tie = []` 且 `segmentTrace cfg (parsePens r h tie) 0 = []`。 -/
theorem fm33_merged_confirmed_seg_erased_after_delay (hinf : fm33HasInfiniteAsc P)
    (cfg : SegRuleConfig) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (MergedBar P)) (i d : Nat),
      IsInclusionFree h ∧ k ≤ d ∧ i + d < h.length ∧
      (fm33MergedConfirmedNth cfg r tie 0 (h.take (i + d + 1)) 0).isSome = true ∧
      (fm33MergedConfirmedAtClock r tie 0 (h.take (i + d + 1)) i ≠ []) ∧
      parsePens r h tie = [] ∧
      segmentTrace cfg (parsePens r h tie) 0 = [] := by
  obtain ⟨g, hg⟩ := hinf
  obtain ⟨_, mFull, i, d, hfree, _, _, hkd, hid, _, hnth, hclk, _, herase⟩ :=
    zz_erasure_master g hg cfg ⟨.up⟩ r tie k
  have hp : parsePens r mFull tie = [] := herase tie
  refine ⟨mFull, i, d, hfree, hkd, hid, hnth, hclk, hp, ?_⟩
  rw [hp]
  exact zz_segmentTrace_nil cfg 0

/-- 在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，对任意笔规则 `r`、破平策略 `tie` 与自然数 `k`，
合并 K 线历史上主配置（起点 `0`）按累积确认笔终点中心合并下标定位的已确认段列表读数 `fm33MergedConfirmedAtClock r tie 0` 不满足 `DelayedCausal`。 -/
theorem fm33_merged_confirmedAtClock_unbounded (hinf : fm33HasInfiniteAsc P)
    (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm33MergedConfirmedAtClock (P := P) r tie 0) k := by
  intro hdc
  obtain ⟨h, i, d, _, hkd, hid, _, hpre, hnil, _⟩ :=
    fm33_merged_confirmed_seg_erased_after_delay hinf .main r tie k
  have heq := zz_delayedCausal_mono hdc hkd h i hid
  have hfull : fm33MergedConfirmedAtClock r tie 0 h i = [] := by
    simp [fm33MergedConfirmedAtClock, hnil, zz_confirmedWithClock_nil]
  exact hpre (heq.trans hfull)

/-- 在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，对任意笔规则 `r`、破平策略 `tie` 与自然数 `k`，
合并 K 线历史上主配置（起点 `0`）按累积确认笔终点中心合并下标定位的已确认段计数读数 `fm33MergedConfirmedCountUpToClock r tie 0` 不满足 `DelayedCausal`。 -/
theorem fm33_merged_confirmedCountUpToClock_unbounded (hinf : fm33HasInfiniteAsc P)
    (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm33MergedConfirmedCountUpToClock (P := P) r tie 0) k := by
  intro hdc
  obtain ⟨h, i, d, _, hkd, hid, _, hpre, hnil, _⟩ :=
    fm33_merged_confirmed_seg_erased_after_delay hinf .main r tie k
  have heq := zz_delayedCausal_mono hdc hkd h i hid
  have hfull : fm33MergedConfirmedCountUpToClock r tie 0 h i = 0 := by
    simp [fm33MergedConfirmedCountUpToClock, hnil, zz_confirmedWithClock_nil]
  have hpos : 0 < fm33MergedConfirmedCountUpToClock r tie 0 (h.take (i + d + 1)) i := by
    unfold fm33MergedConfirmedAtClock at hpre
    have hne : ((fm33ConfirmedWithClock (parsePens r (h.take (i + d + 1)) tie) 0).filter
        fun (_, cIdx) => match (parsePens r (h.take (i + d + 1)) tie)[cIdx]? with
          | some q => q.stop.pivot.center == i
          | none => false) ≠ [] := by
      intro h0; exact hpre (by simp [h0])
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter] at hx
    have hmem : x ∈ (fm33ConfirmedWithClock (parsePens r (h.take (i + d + 1)) tie) 0).filter
        fun (_, cIdx) => match (parsePens r (h.take (i + d + 1)) tie)[cIdx]? with
          | some q => decide (q.stop.pivot.center ≤ i)
          | none => false := by
      rw [List.mem_filter]
      refine ⟨hx.1, ?_⟩
      cases hq : (parsePens r (h.take (i + d + 1)) tie)[x.2]? with
      | none => simp [hq] at hx
      | some q =>
        have hqeq := hx.2
        simp only [hq, beq_iff_eq] at hqeq
        simp [hq, hqeq]
    exact List.length_pos_of_mem hmem
  omega

end


public section

/-- 原始 K 线级延迟后撤销族：若价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`），则对任意线段配置 `cfg`、初始包含策略 `policy`、笔规则 `r`、
破平策略 `tie` 与自然数 `k`，存在原始 K 线历史 `h`、原始下标 `i` 与满足 `k ≤ d` 且 `i + d < h.length` 的延迟 `d`，
使前缀 `h.take (i + d + 1)` 上通用配置读数 `fm33RawConfirmedNth cfg policy r tie 0 _ 0` 为 `some` 且主配置时钟读数 `fm33RawConfirmedAtClockEnd policy r tie 0 _ i` 非空，
而整列 `h` 上 `parsePens r (klineNormalize policy h) tie = []`、
`segmentTrace cfg (parsePens r (klineNormalize policy h) tie) 0 = []` 且 `(segmentBase policy r 0 cfg).build h = ⟨⟨[], .nil⟩⟩`。 -/
theorem fm33_raw_confirmed_seg_erased_after_delay (hinf : fm33HasInfiniteAsc P)
    (cfg : SegRuleConfig) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (Bar P)) (i d : Nat),
      k ≤ d ∧ i + d < h.length ∧
      (fm33RawConfirmedNth cfg policy r tie 0 (h.take (i + d + 1)) 0).isSome = true ∧
      (fm33RawConfirmedAtClockEnd policy r tie 0 (h.take (i + d + 1)) i ≠ []) ∧
      parsePens r (klineNormalize policy h) tie = [] ∧
      segmentTrace cfg (parsePens r (klineNormalize policy h) tie) 0 = [] ∧
      (segmentBase policy r 0 cfg).build h = ⟨⟨[], .nil⟩⟩ := by
  obtain ⟨g, hg⟩ := hinf
  obtain ⟨rawFull, mFull, i, d, _, hkn_full, hkn_pref, hkd, hid, hlen, hnth, _, hclk_r, herase⟩ :=
    zz_erasure_master g hg cfg policy r tie k
  have hp_tie : parsePens r (klineNormalize policy rawFull) tie = [] := by
    rw [hkn_full]; exact herase tie
  have hp_def : parsePens r (klineNormalize policy rawFull) .preferEarlier = [] := by
    rw [hkn_full]; exact herase .preferEarlier
  refine ⟨rawFull, i, d, hkd, by omega, ?_, hclk_r, hp_tie, ?_, ?_⟩
  · unfold fm33RawConfirmedNth
    rw [hkn_pref]
    exact hnth
  · rw [hp_tie]
    exact zz_segmentTrace_nil cfg 0
  · simp [segmentBase, hp_def, parseSegments, zz_segmentTrace_nil]

/-- 在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，对任意初始包含策略 `policy`、笔规则 `r`、破平策略 `tie` 与自然数 `k`，
原始 K 线历史上主配置（起点 `0`）按累积确认笔终点中心合并项原始来源末端定位的已确认段列表读数 `fm33RawConfirmedAtClockEnd policy r tie 0` 不满足 `DelayedCausal`。 -/
theorem fm33_raw_confirmedAtClockEnd_unbounded (hinf : fm33HasInfiniteAsc P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm33RawConfirmedAtClockEnd (P := P) policy r tie 0) k := by
  intro hdc
  obtain ⟨h, i, d, hkd, hid, _, hpre, hnil, _, _⟩ :=
    fm33_raw_confirmed_seg_erased_after_delay hinf .main policy r tie k
  have heq := zz_delayedCausal_mono hdc hkd h i hid
  have hfull : fm33RawConfirmedAtClockEnd policy r tie 0 h i = [] := by
    simp [fm33RawConfirmedAtClockEnd, hnil, zz_confirmedWithClock_nil]
  exact hpre (heq.trans hfull)

/-- 在价格类型存在严格递增无穷序列（`fm33HasInfiniteAsc P`）前提下，对任意初始包含策略 `policy`、笔规则 `r`、破平策略 `tie` 与自然数 `k`，
原始 K 线历史上主配置（起点 `0`）按累积确认笔终点中心合并项原始来源末端定位的已确认段计数读数 `fm33RawConfirmedCountUpToClockEnd policy r tie 0` 不满足 `DelayedCausal`。 -/
theorem fm33_raw_confirmedCountUpToClockEnd_unbounded (hinf : fm33HasInfiniteAsc P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ¬ DelayedCausal (fm33RawConfirmedCountUpToClockEnd (P := P) policy r tie 0) k := by
  intro hdc
  obtain ⟨h, i, d, hkd, hid, _, hpre, hnil, _, _⟩ :=
    fm33_raw_confirmed_seg_erased_after_delay hinf .main policy r tie k
  have heq := zz_delayedCausal_mono hdc hkd h i hid
  have hfull : fm33RawConfirmedCountUpToClockEnd policy r tie 0 h i = 0 := by
    simp [fm33RawConfirmedCountUpToClockEnd, hnil, zz_confirmedWithClock_nil]
  have hpos : 0 < fm33RawConfirmedCountUpToClockEnd policy r tie 0 (h.take (i + d + 1)) i := by
    unfold fm33RawConfirmedAtClockEnd at hpre
    have hne : ((fm33ConfirmedWithClock (parsePens r (klineNormalize policy (h.take (i + d + 1))) tie) 0).filter
        fun (_, cIdx) => match (parsePens r (klineNormalize policy (h.take (i + d + 1))) tie)[cIdx]? with
          | some q => q.stop.pivot.middle.source.last == i
          | none => false) ≠ [] := by
      intro h0; exact hpre (by simp [h0])
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter] at hx
    have hmem : x ∈ (fm33ConfirmedWithClock (parsePens r (klineNormalize policy (h.take (i + d + 1))) tie) 0).filter
        fun (_, cIdx) => match (parsePens r (klineNormalize policy (h.take (i + d + 1))) tie)[cIdx]? with
          | some q => decide (q.stop.pivot.middle.source.last ≤ i)
          | none => false := by
      rw [List.mem_filter]
      refine ⟨hx.1, ?_⟩
      cases hq : (parsePens r (klineNormalize policy (h.take (i + d + 1))) tie)[x.2]? with
      | none => simp [hq] at hx
      | some q =>
        have hqeq := hx.2
        simp only [hq, beq_iff_eq] at hqeq
        simp [hq, hqeq]
    exact List.length_pos_of_mem hmem
  omega

end

end Chan.Proofs.SegmentBasics
