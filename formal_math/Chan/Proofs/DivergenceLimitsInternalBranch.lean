module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.RealEndpoints

/-!
# #2556 第 2 处：内部反转支入枢窗候选读法与一般性定理

本模块承载票 #2556 第 2 处（`Chan.Defs.Dynamics.DivGeometry.confirmedCase?` 内部反转支的入枢窗）
的带参数候选定义与一般性定理。

## 候选定义的放置说明

按 `formal_math/verification/runner/run.py` 的导入道规则，`Chan.Proofs.*` 不得导入 `ChanTest.*`。
因此，被一般性定理陈述直接引用的候选读法定义
（`Chan.Proofs.DivergenceLimitsInternalBranch.InternalScopeMode` 与
`Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith`）放置在本证明命名空间内，
不放进 `Chan/Defs/`，不属于主干受锁声明。

## 教义口径（以 #2556 结论为准）

1. 第 2 处结论登记为未决，主干现行 `Chan.Defs.Dynamics.DivGeometry.confirmedCase?` 不改。
2. 已证事实：主干现行写法（以 `z.start` 调用盘整背驰，即 B1）的入枢窗恒为空，
   与显式只调再离窗（B5）对所有输入逐点相等；把起点改为走势起点（B2）或前一枢起点（B3）的两种写法，
   对任意输入均不再返回 `some .internalReversal`（不排除返回别的标签）；
   把起点改为前一枢结束点 `prev.stop`（B4）会在两枢之间存在连接段时打开入枢窗，
   并在 B1 返回 `some .internalReversal` 时亦返回 `some .internalReversal`。
3. 在倒数两枢紧邻（`prev.stop = z.start`）或 B4 入枢窗不存在或不通过所给 `spec` 的 `passes` 时，
   B1 与 B4 相等（两个充分一致域，未断言充要刻画）。
4. B4 并非改法的单一选项：多段连接上取末段与取整段结果可相反，见 `ChanTest.Fm2556InternalBranchWitnesses`。
-/

@[expose] public section

namespace Chan.Proofs.DivergenceLimitsInternalBranch

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry

/-- #2556 研究的内部反转支盘整背驰起点候选读法枚举，未落地为主干定义。
主干现行的是 `Chan.Defs.Dynamics.DivGeometry.confirmedCase?`（对应 `.zStart`，
逐定义相等见 `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq`）。 -/
inductive InternalScopeMode where
  /-- B1：主干现行，以末枢起点 `z.start` 调用 `Chan.Defs.Dynamics.ConsolDiv`。 -/
  | zStart
  /-- B2：以走势起点 `since` 调用 `Chan.Defs.Dynamics.ConsolDiv`。 -/
  | trendSince
  /-- B3：以倒数第二枢起点 `prev.start` 调用 `Chan.Defs.Dynamics.ConsolDiv`。 -/
  | prevStart
  /-- B4：以倒数第二枢结束点 `prev.stop` 调用 `Chan.Defs.Dynamics.ConsolDiv`。 -/
  | prevStop
  /-- B5：显式只以 `z.start` 调用再离窗 `Chan.Defs.Dynamics.ConsolDivRepeat`。 -/
  | repeatOnly
  deriving DecidableEq

/-- #2556 研究的参数化趋势终结分类候选读法，未落地为主干定义。
主干现行的是 `Chan.Defs.Dynamics.DivGeometry.confirmedCase?`；其与 `.zStart` 分支逐定义相等，
见 `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq`。
分类器同时读取前缀 `h` 与延拓 `h ++ tail`，在延拓观察末时求值。 -/
def confirmedCaseWith (scopeMode : InternalScopeMode)
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) : Option TrendEndCase := do
  let some f := analyse depth h | none
  let some g := analyse depth (h ++ tail) | none
  let zs := sameScope f.stage since h.length
  guard (trendSide side zs && !tail.isEmpty)
  let z ← zs.getLast?
  let z' ← g.stage.ledger.centers.find? fun v =>
    decide (v.start = z.start ∧ v.a = z.a ∧ v.b = z.b ∧ v.c = z.c)
  let kind := match side with | .up => TrendKind.uptrend | .down => TrendKind.downtrend
  let finished ← g.stage.ledger.completed.find? fun b =>
    decide (b.first = since ∧ classifyTrend b = some kind ∧ b.centers.getLast? = some z')
  let endZ ← lastRaw? z'
  let w := spec.window.later
  if endZ ≤ w.first && g.stage.steps[finished.stop-1]?.any (fun s => s.source.last == w.last) &&
      TrendDiv rule analyse depth since h side spec mode &&
      DivConfirmed rule analyse depth since h tail side spec mode then return .divergentExit
  let opposite := side.flip
  let internalDiv : Bool := match scopeMode with
    | .zStart => ConsolDiv rule analyse depth z.start h side spec mode
    | .trendSince => ConsolDiv rule analyse depth since h side spec mode
    | .prevStart =>
      match zs.reverse with
      | _ :: prev :: _ => ConsolDiv rule analyse depth prev.start h side spec mode
      | _ => false
    | .prevStop =>
      match zs.reverse with
      | _ :: prev :: _ => ConsolDiv rule analyse depth prev.stop h side spec mode
      | _ => false
    | .repeatOnly => ConsolDivRepeat rule analyse depth z.start h side spec mode
  if w.last ≤ endZ && internalDiv &&
      [z'.stop - 1, z'.stop].any (fun i =>
        g.stage.steps[i]?.any fun s => h.length ≤ s.source.last &&
          leaveAt g.stage z' opposite i) then return .internalReversal
  let i ← z'.departureIndex? opposite g.stage.steps
  let retest ← g.stage.steps[i+1]?
  guard (h.length ≤ retest.source.last)
  return .reverseThird

/-- B1（`.zStart`）与主干现行 `Chan.Defs.Dynamics.DivGeometry.confirmedCase?` 逐定义相等。 -/
theorem confirmedCaseWith_zStart_eq (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    confirmedCaseWith .zStart rule analyse depth since h tail side spec mode =
    confirmedCase? rule analyse depth since h tail side spec mode :=
  rfl

/-! ### 核心作用域引理与一般性定理 -/

private theorem center_start_lt_stop (z : Center ℚ) : z.start < z.stop := by
  simp [Center.stop, Center.cover]

private theorem sameScope_no_marks_of_nonempty {d : Decomposition ℚ} {s n : Nat}
    (hne : sameScope d s n ≠ []) :
    d.marks.any (fun j => s < j && d.steps[j-1]?.any (fun seg => seg.source.last+1 < n)) = false := by
  unfold sameScope at hne
  cases h : d.marks.any (fun j => s < j && d.steps[j-1]?.any (fun seg => seg.source.last+1 < n)) with
  | false => rfl
  | true => simp [h] at hne

private theorem sameScope_no_marks_mono {d : Decomposition ℚ} {s₁ s₂ n : Nat}
    (hle : s₁ ≤ s₂)
    (h1 : d.marks.any (fun j => s₁ < j && d.steps[j-1]?.any (fun seg => seg.source.last+1 < n)) = false) :
    d.marks.any (fun j => s₂ < j && d.steps[j-1]?.any (fun seg => seg.source.last+1 < n)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h2
  obtain ⟨j, hj, ha⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  have h1t : d.marks.any (fun j => s₁ < j && d.steps[j-1]?.any (fun seg => seg.source.last+1 < n)) = true :=
    List.any_eq_true.mpr ⟨j, hj, by simp [lt_of_le_of_lt hle ha.1, ha.2]⟩
  rw [h1] at h1t
  cases h1t

private theorem sameScope_eq_filter_of_ge {d : Decomposition ℚ} {s₁ s₂ n : Nat}
    (hle : s₁ ≤ s₂)
    (hne : sameScope d s₁ n ≠ []) :
    sameScope d s₂ n = (sameScope d s₁ n).filter (fun v => decide (s₂ ≤ v.start)) := by
  have hno1 := sameScope_no_marks_of_nonempty hne
  have hno2 := sameScope_no_marks_mono hle hno1
  unfold sameScope
  rw [hno1, hno2]
  simp only [Bool.false_eq_true, ↓reduceIte, List.filter_filter]
  apply List.filter_congr
  intro v _
  by_cases h : s₂ ≤ v.start
  · simp [h, le_trans hle h]
  · simp [h]

/-- 若同一 `(d, s, n)` 上 `sameScope d s n` 的末项为 `z`，则从 `z.start` 重筛作用域恰为单元素 `[z]`。 -/
theorem sameScope_zStart_is_singleton (d : Decomposition ℚ) (s n : Nat) (z : Center ℚ)
    (hz : (sameScope d s n).getLast? = some z) :
    sameScope d z.start n = [z] := by
  obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hz
  have hne : sameScope d s n ≠ [] := by rw [hpre]; simp
  have hno := sameScope_no_marks_of_nonempty hne
  have hmem : z ∈ sameScope d s n := by rw [hpre]; exact List.mem_append_right _ List.mem_cons_self
  have hsz : s ≤ z.start := by
    unfold sameScope at hmem
    rw [hno] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.2
  rw [sameScope_eq_filter_of_ge hsz hne, hpre, List.filter_append]
  have hord : (sameScope d s n).Pairwise (fun a b => a.stop ≤ b.start) := by
    unfold sameScope
    rw [hno]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact d.ledger.chronological.filter _
  rw [hpre, List.pairwise_append] at hord
  have hpre_nil : pre.filter (fun v => decide (z.start ≤ v.start)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have hle := hord.2.2 a ha z List.mem_cons_self
    have hlt := lt_of_lt_of_le (center_start_lt_stop a) hle
    simp [not_le.mpr hlt]
  simp [hpre_nil]

/-- 在同一 `(d, s, n)` 上，若 `(sameScope d s n).reverse = z :: prev :: rest`，
则从前一枢结束点 `prev.stop` 重筛作用域恰为单元素 `[z]`。 -/
theorem sameScope_prevStop_is_singleton (d : Decomposition ℚ) (s n : Nat)
    (z prev : Center ℚ) (rest : List (Center ℚ))
    (hrev : (sameScope d s n).reverse = z :: prev :: rest) :
    sameScope d prev.stop n = [z] := by
  have heq : sameScope d s n = rest.reverse ++ [prev, z] := by
    have h := congrArg List.reverse hrev
    simpa [List.reverse_cons, List.append_assoc] using h
  have hne : sameScope d s n ≠ [] := by rw [heq]; simp
  have hno := sameScope_no_marks_of_nonempty hne
  have hord : (sameScope d s n).Pairwise (fun a b => a.stop ≤ b.start) := by
    unfold sameScope
    rw [hno]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact d.ledger.chronological.filter _
  have hpmem : prev ∈ sameScope d s n := by rw [heq]; simp
  have hs_prev : s ≤ prev.start := by
    unfold sameScope at hpmem
    rw [hno] at hpmem
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, decide_eq_true_eq] at hpmem
    exact hpmem.2
  have hs_pstop : s ≤ prev.stop := le_trans hs_prev (le_of_lt (center_start_lt_stop prev))
  rw [sameScope_eq_filter_of_ge hs_pstop hne, heq, List.filter_append]
  rw [heq, List.pairwise_append] at hord
  have hprev_z : prev.stop ≤ z.start := by
    have h2 := hord.2.1
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at h2
    exact h2.1
  have hrest_nil : rest.reverse.filter (fun v => decide (prev.stop ≤ v.start)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have ha_prev : a.stop ≤ prev.start := hord.2.2 a ha prev (by simp)
    have hlt1 : a.start < prev.start := lt_of_lt_of_le (center_start_lt_stop a) ha_prev
    have hlt2 : a.start < prev.stop := lt_trans hlt1 (center_start_lt_stop prev)
    simp [not_le.mpr hlt2]
  have hprev_not : ¬ prev.stop ≤ prev.start := not_le.mpr (center_start_lt_stop prev)
  simp [hrest_nil, hprev_not, hprev_z]

/-- 在同一 `(d, s, n)` 上，若 `(sameScope d s n).reverse = z :: prev :: rest`，
则从前一枢起点 `prev.start` 重筛作用域的长度至少为 2（包含 `prev` 与 `z`）。 -/
theorem sameScope_prevStart_length_ge_two (d : Decomposition ℚ) (s n : Nat)
    (z prev : Center ℚ) (rest : List (Center ℚ))
    (hrev : (sameScope d s n).reverse = z :: prev :: rest) :
    2 ≤ (sameScope d prev.start n).length := by
  have heq : sameScope d s n = rest.reverse ++ [prev, z] := by
    have h := congrArg List.reverse hrev
    simpa [List.reverse_cons, List.append_assoc] using h
  have hne : sameScope d s n ≠ [] := by rw [heq]; simp
  have hno := sameScope_no_marks_of_nonempty hne
  have hord : (sameScope d s n).Pairwise (fun a b => a.stop ≤ b.start) := by
    unfold sameScope
    rw [hno]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact d.ledger.chronological.filter _
  have hpmem : prev ∈ sameScope d s n := by rw [heq]; simp
  have hs_prev : s ≤ prev.start := by
    unfold sameScope at hpmem
    rw [hno] at hpmem
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, decide_eq_true_eq] at hpmem
    exact hpmem.2
  rw [sameScope_eq_filter_of_ge hs_prev hne, heq, List.filter_append]
  rw [heq, List.pairwise_append] at hord
  have hprev_z : prev.start ≤ z.start := by
    have h2 := hord.2.1
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at h2
    exact le_trans (le_of_lt (center_start_lt_stop prev)) h2.1
  simp [hprev_z]

/-- 当 `sameScope f.stage s h.length` 长度至少为 2 时，`consolWindowPair` 返回 `(none, none)`。 -/
theorem consolWindowPair_of_length_ge_two {r k h} (f : DivFrame r k h) (s : Nat) (side : Dir)
    (hge : 2 ≤ (sameScope f.stage s h.length).length) :
    consolWindowPair f s side = (none, none) := by
  unfold consolWindowPair
  cases hs : sameScope f.stage s h.length with
  | nil => simp [hs] at hge
  | cons a t =>
    cases t with
    | nil => simp [hs] at hge
    | cons b t' => simp [Id.run, pure]

/-- 当两个起点 `s₁`、`s₂` 对应的作用域均恰为同一单元素 `[z]` 时，
`consolWindowPair` 的第二分量（再离窗）相等。 -/
theorem consolWindowPair_departure_eq_of_same_singleton {r k h} (f : DivFrame r k h)
    (s₁ s₂ : Nat) (side : Dir) (z : Center ℚ)
    (h1 : sameScope f.stage s₁ h.length = [z])
    (h2 : sameScope f.stage s₂ h.length = [z]) :
    (consolWindowPair f s₁ side).2 = (consolWindowPair f s₂ side).2 := by
  unfold consolWindowPair
  rw [h1, h2]
  cases hopen : f.opened with
  | none => rfl
  | some j =>
    cases hspan : span? j (h.length - 1) with
    | none => simp [Id.run, pure, hspan]
    | some c =>
      cases hbd : bounds? h c with
      | none => simp [Id.run, pure, hspan, hbd]
      | some pq =>
        cases hout : h.getLast? with
        | none => simp [Id.run, pure, hspan, hbd]
        | some out =>
          simp only [Id.run, pure, hspan, hbd]
          split <;> rfl

/-- 当 `sameScope f.stage z.start h.length = [z]` 时，以 `z.start` 调用 `consolWindowPair`
的入枢窗分量恒为 `none`。 -/
theorem consolWindowPair_zStart_entry_none {r k h} (f : DivFrame r k h) (side : Dir) (z : Center ℚ)
    (hscope : sameScope f.stage z.start h.length = [z]) :
    (consolWindowPair f z.start side).1 = none := by
  unfold consolWindowPair
  rw [hscope]
  cases hopen : f.opened with
  | none => rfl
  | some j =>
    cases hspan : span? j (h.length - 1) with
    | none => simp [Id.run, hspan, pure]
    | some c =>
      cases hbd : bounds? h c with
      | none => simp [Id.run, hspan, hbd, pure]
      | some pq =>
        cases hout : h.getLast? with
        | none => simp [Id.run, hspan, hbd, pure]
        | some out =>
          simp only [Id.run, hspan, hbd]
          split
          · simp [pure, guard, Option.bind]
          · simp [pure]

/-- 把 `confirmedCaseWith` 在取得末枢 `z` 之后的公共后缀按 `internalDiv : Bool` 参数化。 -/
private def confirmedCaseSuffix
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (g : DivFrame rule depth (h ++ tail)) (z : Center ℚ) (internalDiv : Bool) :
    Option TrendEndCase := do
  let z' ← g.stage.ledger.centers.find? fun v =>
    decide (v.start = z.start ∧ v.a = z.a ∧ v.b = z.b ∧ v.c = z.c)
  let kind := match side with | .up => TrendKind.uptrend | .down => TrendKind.downtrend
  let finished ← g.stage.ledger.completed.find? fun b =>
    decide (b.first = since ∧ classifyTrend b = some kind ∧ b.centers.getLast? = some z')
  let endZ ← lastRaw? z'
  let w := spec.window.later
  if endZ ≤ w.first && g.stage.steps[finished.stop-1]?.any (fun s => s.source.last == w.last) &&
      TrendDiv rule analyse depth since h side spec mode &&
      DivConfirmed rule analyse depth since h tail side spec mode then return .divergentExit
  let opposite := side.flip
  if w.last ≤ endZ && internalDiv &&
      [z'.stop - 1, z'.stop].any (fun i =>
        g.stage.steps[i]?.any fun s => h.length ≤ s.source.last &&
          leaveAt g.stage z' opposite i) then return .internalReversal
  let i ← z'.departureIndex? opposite g.stage.steps
  let retest ← g.stage.steps[i+1]?
  guard (h.length ≤ retest.source.last)
  return .reverseThird

private theorem confirmedCaseSuffix_false_ne_internal
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (g : DivFrame rule depth (h ++ tail)) (z : Center ℚ) :
    confirmedCaseSuffix rule analyse depth since h tail side spec mode g z false ≠
      some .internalReversal := by
  intro heq
  unfold confirmedCaseSuffix at heq
  simp only [bind, Option.bind] at heq
  cases hz' : g.stage.ledger.centers.find? (fun v => decide (v.start = z.start ∧ v.a = z.a ∧ v.b = z.b ∧ v.c = z.c)) with
  | none => rw [hz'] at heq; cases heq
  | some z' =>
    rw [hz'] at heq; dsimp only at heq
    cases hfin : g.stage.ledger.completed.find? (fun b => decide (b.first = since ∧ classifyTrend b = some (match side with | .up => TrendKind.uptrend | .down => TrendKind.downtrend) ∧ b.centers.getLast? = some z')) with
    | none => rw [hfin] at heq; cases heq
    | some fin =>
      rw [hfin] at heq; dsimp only at heq
      cases hend : lastRaw? z' with
      | none => rw [hend] at heq; cases heq
      | some endZ =>
        rw [hend] at heq; dsimp only at heq
        split at heq
        · simp [pure] at heq
        · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at heq
          cases hi : z'.departureIndex? side.flip g.stage.steps with
          | none => rw [hi] at heq; cases heq
          | some i =>
            rw [hi] at heq; dsimp only at heq
            cases hr : g.stage.steps[i + 1]? with
            | none => rw [hr] at heq; cases heq
            | some rt =>
              rw [hr] at heq; dsimp only at heq
              by_cases hrt : h.length ≤ rt.source.last <;> simp [guard, hrt, pure] at heq

private theorem confirmedCaseSuffix_mono_internal
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (g : DivFrame rule depth (h ++ tail)) (z : Center ℚ) (b₁ b₂ : Bool)
    (himp : b₁ = true → b₂ = true)
    (h1 : confirmedCaseSuffix rule analyse depth since h tail side spec mode g z b₁ = some .internalReversal) :
    confirmedCaseSuffix rule analyse depth since h tail side spec mode g z b₂ = some .internalReversal := by
  cases b₁ with
  | false => exact absurd h1 (confirmedCaseSuffix_false_ne_internal rule analyse depth since h tail side spec mode g z)
  | true =>
    rw [himp rfl]
    exact h1

/-- 逐点相等定理：主干现行写法（B1，`.zStart`）与显式只调再离窗（B5，`.repeatOnly`）
对任意输入返回结果逐点相等。 -/
theorem confirmedCaseWith_zStart_eq_repeatOnly (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    confirmedCaseWith .zStart rule analyse depth since h tail side spec mode =
    confirmedCaseWith .repeatOnly rule analyse depth since h tail side spec mode := by
  unfold confirmedCaseWith
  cases hf : analyse depth h with
  | none => rfl
  | some f =>
    cases hg : analyse depth (h ++ tail) with
    | none => rfl
    | some g =>
      simp only [bind, Option.bind]
      cases hgd : (trendSide side (sameScope f.stage since h.length) && !tail.isEmpty) with
      | false => rfl
      | true =>
        simp only [guard, ↓reduceIte, pure]
        cases hz : (sameScope f.stage since h.length).getLast? with
        | none => rfl
        | some z =>
          have hsing : sameScope f.stage z.start h.length = [z] :=
            sameScope_zStart_is_singleton f.stage since h.length z hz
          have hentry : (consolWindowPair f z.start side).1 = none :=
            consolWindowPair_zStart_entry_none f side z hsing
          have hconsol : ConsolDiv rule analyse depth z.start h side spec mode =
              ConsolDivRepeat rule analyse depth z.start h side spec mode := by
            unfold ConsolDiv ConsolDivRepeat consolWindows
            rw [hf]
            simp only [Option.any_some]
            rw [show (consolWindowPair f z.start side) = (none, (consolWindowPair f z.start side).2) from by
              cases hp : consolWindowPair f z.start side
              rw [hp] at hentry; simp at hentry; subst hentry; rfl]
            simp only [Option.toList_none, List.nil_append]
            cases (consolWindowPair f z.start side).2 <;> simp
          simp only [hconsol]

/-- B2（`.trendSince`）对任意规则、分析器、深度、起点、行情、后缀、方向、规格与力度档均不返回
`some .internalReversal`（不排除返回 `some .divergentExit`、`some .reverseThird` 或 `none`）。 -/
theorem confirmedCaseWith_trendSince_never_internal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    confirmedCaseWith .trendSince rule analyse depth since h tail side spec mode ≠
      some .internalReversal := by
  intro heq
  unfold confirmedCaseWith at heq
  cases hf : analyse depth h with
  | none => simp [hf] at heq
  | some f =>
    cases hg : analyse depth (h ++ tail) with
    | none => simp [hf, hg] at heq
    | some g =>
      simp only [hf, hg, bind, Option.bind] at heq
      cases hgd : (trendSide side (sameScope f.stage since h.length) && !tail.isEmpty) with
      | false => simp [hgd, guard] at heq
      | true =>
        have hlen : 2 ≤ (sameScope f.stage since h.length).length := by
          simp only [Bool.and_eq_true, trendSide, decide_eq_true_eq] at hgd
          exact hgd.1.1
        have hpair : consolWindowPair f since side = (none, none) :=
          consolWindowPair_of_length_ge_two f since side hlen
        have hcd : ConsolDiv rule analyse depth since h side spec mode = false := by
          unfold ConsolDiv consolWindows
          rw [hf]
          simp only [Option.any_some]
          rw [hpair]
          rfl
        simp only [hgd, guard, ↓reduceIte, pure] at heq
        cases hz : (sameScope f.stage since h.length).getLast? with
        | none => rw [hz] at heq; cases heq
        | some z =>
          rw [hz] at heq; dsimp only at heq
          rw [hcd] at heq
          exact confirmedCaseSuffix_false_ne_internal rule analyse depth since h tail side spec mode g z heq

/-- B3（`.prevStart`）对任意规则、分析器、深度、起点、行情、后缀、方向、规格与力度档均不返回
`some .internalReversal`（不排除返回其他标签或 `none`）。 -/
theorem confirmedCaseWith_prevStart_never_internal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    confirmedCaseWith .prevStart rule analyse depth since h tail side spec mode ≠
      some .internalReversal := by
  intro heq
  unfold confirmedCaseWith at heq
  cases hf : analyse depth h with
  | none => simp [hf] at heq
  | some f =>
    cases hg : analyse depth (h ++ tail) with
    | none => simp [hf, hg] at heq
    | some g =>
      simp only [hf, hg, bind, Option.bind] at heq
      cases hgd : (trendSide side (sameScope f.stage since h.length) && !tail.isEmpty) with
      | false => simp [hgd, guard] at heq
      | true =>
        simp only [hgd, guard, ↓reduceIte, pure] at heq
        cases hz : (sameScope f.stage since h.length).getLast? with
        | none => rw [hz] at heq; cases heq
        | some z =>
          rw [hz] at heq; dsimp only at heq
          cases hrev : (sameScope f.stage since h.length).reverse with
          | nil =>
            simp only [hrev] at heq
            exact confirmedCaseSuffix_false_ne_internal rule analyse depth since h tail side spec mode g z heq
          | cons z1 rest1 =>
            cases rest1 with
            | nil =>
              simp only [hrev] at heq
              exact confirmedCaseSuffix_false_ne_internal rule analyse depth since h tail side spec mode g z heq
            | cons prev rest2 =>
              have hlen := sameScope_prevStart_length_ge_two f.stage since h.length z1 prev rest2 hrev
              have hpair := consolWindowPair_of_length_ge_two f prev.start side hlen
              have hcd : ConsolDiv rule analyse depth prev.start h side spec mode = false := by
                unfold ConsolDiv consolWindows
                rw [hf]
                simp only [Option.any_some]
                rw [hpair]
                rfl
              simp only [hrev, hcd] at heq
              exact confirmedCaseSuffix_false_ne_internal rule analyse depth since h tail side spec mode g z heq

/-- 单调保留定理：当主干现行写法 B1（`.zStart`）返回 `some .internalReversal` 时，
B4（`.prevStop`）亦返回 `some .internalReversal`。 -/
theorem b1_internal_implies_b4_internal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hb1 : confirmedCaseWith .zStart rule analyse depth since h tail side spec mode = some .internalReversal) :
    confirmedCaseWith .prevStop rule analyse depth since h tail side spec mode = some .internalReversal := by
  unfold confirmedCaseWith at hb1 ⊢
  cases hf : analyse depth h with
  | none => simp [hf] at hb1
  | some f =>
    cases hg : analyse depth (h ++ tail) with
    | none => simp [hf, hg] at hb1
    | some g =>
      simp only [hf, hg, bind, Option.bind] at hb1 ⊢
      cases hgd : (trendSide side (sameScope f.stage since h.length) && !tail.isEmpty) with
      | false => simp [hgd, guard] at hb1
      | true =>
        simp only [hgd, guard, ↓reduceIte, pure] at hb1 ⊢
        have hlen : 2 ≤ (sameScope f.stage since h.length).length := by
          simp only [Bool.and_eq_true, trendSide, decide_eq_true_eq] at hgd
          exact hgd.1.1
        cases hrev : (sameScope f.stage since h.length).reverse with
        | nil =>
          have : (sameScope f.stage since h.length).reverse.length = 0 := by simp [hrev]
          rw [List.length_reverse] at this; omega
        | cons z1 rest1 =>
          cases rest1 with
          | nil =>
            have : (sameScope f.stage since h.length).reverse.length = 1 := by simp [hrev]
            rw [List.length_reverse] at this; omega
          | cons prev rest2 =>
            have hgetLast : (sameScope f.stage since h.length).getLast? = some z1 := by
              rw [← List.head?_reverse, hrev]; rfl
            rw [hgetLast] at hb1 ⊢; dsimp only at hb1 ⊢
            have hsing1 := sameScope_zStart_is_singleton f.stage since h.length z1 hgetLast
            have hsing4 := sameScope_prevStop_is_singleton f.stage since h.length z1 prev rest2 hrev
            have hdep := consolWindowPair_departure_eq_of_same_singleton f z1.start prev.stop side z1 hsing1 hsing4
            have hentry1 := consolWindowPair_zStart_entry_none f side z1 hsing1
            have himp : ConsolDiv rule analyse depth z1.start h side spec mode = true →
                ConsolDiv rule analyse depth prev.stop h side spec mode = true := by
              intro hcd1
              unfold ConsolDiv consolWindows at hcd1 ⊢
              rw [hf] at hcd1 ⊢
              simp only [Option.any_some, List.any_append, Bool.or_eq_true] at hcd1 ⊢
              rcases hcd1 with h1 | h2
              · rw [hentry1] at h1; simp at h1
              · right; rw [← hdep]; exact h2
            exact confirmedCaseSuffix_mono_internal rule analyse depth since h tail side spec mode g z1 _ _ himp hb1

/-- 充分一致域：当倒数两枢紧邻（`prev.stop = z.start`）时，B1 与 B4 逐点相等（充分条件）。 -/
theorem b1_eq_b4_when_adjacent_centers (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hadj : ∀ f, analyse depth h = some f →
      ∀ z prev rest, (sameScope f.stage since h.length).reverse = z :: prev :: rest →
        prev.stop = z.start) :
    confirmedCaseWith .zStart rule analyse depth since h tail side spec mode =
    confirmedCaseWith .prevStop rule analyse depth since h tail side spec mode := by
  unfold confirmedCaseWith
  cases hf : analyse depth h with
  | none => rfl
  | some f =>
    cases hg : analyse depth (h ++ tail) with
    | none => rfl
    | some g =>
      simp only [bind, Option.bind]
      cases hgd : (trendSide side (sameScope f.stage since h.length) && !tail.isEmpty) with
      | false => rfl
      | true =>
        simp only [guard, ↓reduceIte, pure]
        have hlen : 2 ≤ (sameScope f.stage since h.length).length := by
          simp only [Bool.and_eq_true, trendSide, decide_eq_true_eq] at hgd
          exact hgd.1.1
        cases hrev : (sameScope f.stage since h.length).reverse with
        | nil =>
          have : (sameScope f.stage since h.length).reverse.length = 0 := by simp [hrev]
          rw [List.length_reverse] at this; omega
        | cons z1 rest1 =>
          cases rest1 with
          | nil =>
            have : (sameScope f.stage since h.length).reverse.length = 1 := by simp [hrev]
            rw [List.length_reverse] at this; omega
          | cons prev rest2 =>
            have hgetLast : (sameScope f.stage since h.length).getLast? = some z1 := by
              rw [← List.head?_reverse, hrev]; rfl
            have heq := hadj f hf z1 prev rest2 hrev
            rw [hgetLast]
            simp only [heq]

/-- 充分一致域：当 `prev.stop` 下的入枢窗不存在或不通过所给 `spec` 的 `passes` 时，
B1 与 B4 逐点相等（充分条件）。 -/
theorem b1_eq_b4_when_entry_window_fails (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hnoentry : ∀ f, analyse depth h = some f →
      ∀ z prev rest, (sameScope f.stage since h.length).reverse = z :: prev :: rest →
        (consolWindowPair f prev.stop side).1.any (passes mode spec h side) = false) :
    confirmedCaseWith .zStart rule analyse depth since h tail side spec mode =
    confirmedCaseWith .prevStop rule analyse depth since h tail side spec mode := by
  unfold confirmedCaseWith
  cases hf : analyse depth h with
  | none => rfl
  | some f =>
    cases hg : analyse depth (h ++ tail) with
    | none => rfl
    | some g =>
      simp only [bind, Option.bind]
      cases hgd : (trendSide side (sameScope f.stage since h.length) && !tail.isEmpty) with
      | false => rfl
      | true =>
        simp only [guard, ↓reduceIte, pure]
        have hlen : 2 ≤ (sameScope f.stage since h.length).length := by
          simp only [Bool.and_eq_true, trendSide, decide_eq_true_eq] at hgd
          exact hgd.1.1
        cases hrev : (sameScope f.stage since h.length).reverse with
        | nil =>
          have : (sameScope f.stage since h.length).reverse.length = 0 := by simp [hrev]
          rw [List.length_reverse] at this; omega
        | cons z1 rest1 =>
          cases rest1 with
          | nil =>
            have : (sameScope f.stage since h.length).reverse.length = 1 := by simp [hrev]
            rw [List.length_reverse] at this; omega
          | cons prev rest2 =>
            have hgetLast : (sameScope f.stage since h.length).getLast? = some z1 := by
              rw [← List.head?_reverse, hrev]; rfl
            rw [hgetLast]
            have hsing1 := sameScope_zStart_is_singleton f.stage since h.length z1 hgetLast
            have hsing4 := sameScope_prevStop_is_singleton f.stage since h.length z1 prev rest2 hrev
            have hdep := consolWindowPair_departure_eq_of_same_singleton f z1.start prev.stop side z1 hsing1 hsing4
            have hentry1 := consolWindowPair_zStart_entry_none f side z1 hsing1
            have hentry4 := hnoentry f hf z1 prev rest2 hrev
            have hcd_eq : ConsolDiv rule analyse depth z1.start h side spec mode =
                ConsolDiv rule analyse depth prev.stop h side spec mode := by
              unfold ConsolDiv consolWindows
              rw [hf]
              simp only [Option.any_some, List.any_append]
              have h1 : (consolWindowPair f z1.start side).1.toList.any (passes mode spec h side) = false := by
                rw [hentry1]; rfl
              have h4 : (consolWindowPair f prev.stop side).1.toList.any (passes mode spec h side) = false := by
                cases he : (consolWindowPair f prev.stop side).1 with
                | none => rfl
                | some w => rw [he] at hentry4; simpa using hentry4
              rw [h1, h4, hdep]
            simp only [hcd_eq]

end Chan.Proofs.DivergenceLimitsInternalBranch
