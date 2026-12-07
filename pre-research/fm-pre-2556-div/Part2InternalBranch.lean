import Chan.Defs.Dynamics.Divergence
import Chan.Proofs.RealEndpoints
import Mathlib.Tactic

namespace Research2556.Part2

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.RealEndpoints

/-! ## 第 2 处：内部反转支的入枢窗 -/

/-- 第二支（内部反转支）调用盘整背驰时的五种候选规格。 -/
inductive InternalScopeMode where
  | zStart     -- B1: 主干现行，以 z.start 为起点调用 ConsolDiv
  | trendSince -- B2: 以走势起点 since 为起点调用 ConsolDiv
  | prevStart  -- B3: 以倒数第二枢起点 prev.start 为起点调用 ConsolDiv
  | prevStop   -- B4: 以倒数第二枢结束点 prev.stop 为起点调用 ConsolDiv
  | repeatOnly -- B5: 显式只调用 ConsolDivRepeat（以 z.start 为起点）
  deriving DecidableEq

/-- 将主干 `DivGeometry.confirmedCase?` 的第二支起点/盘背调用参数化。 -/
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

/-- B1 与主干 `DivGeometry.confirmedCase?` 逐定义相等。 -/
theorem confirmedCaseWith_zStart_eq (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    confirmedCaseWith .zStart rule analyse depth since h tail side spec mode =
    confirmedCase? rule analyse depth since h tail side spec mode :=
  rfl

/-! ### 核心作用域引理与全称定理 -/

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

/-- 复核独审全称定理：若外层 `sameScope d s n` 末项为 `z`，则 `sameScope d z.start n = [z]`。 -/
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

/-- B4 核心全称定理：只要外层 `sameScope d s n` 的倒数两项为 `prev` 与 `z`（`reverse = z :: prev :: rest`），
则从 `prev.stop` 重筛作用域精确等于单元素 `[z]`。 -/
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

/-- B3 核心全称引理：若 `reverse = z :: prev :: rest`，则 `sameScope d prev.start n` 长度至少为 2（含 `prev` 与 `z`）。 -/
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

/-- 当作用域长度至少为 2 时，`consolWindowPair` 必返回 `(none, none)`。 -/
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

/-- 当 `sameScope f.stage s h.length = [z]` 时，再离窗分量不依赖起点参数 `s`，只依赖 `z`。 -/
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

/-- 在 `z.start` 处入枢窗恒为 `none`。 -/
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

/-- 把 `confirmedCaseWith` 在 `hz : zs.getLast? = some z` 之后的公共后缀按 `internalDiv : Bool` 参数化。 -/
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

/-- 全称等价定理：B1（主干 `z.start`）与 B5（显式只调 `ConsolDivRepeat`）在所有输入上逐点相等。 -/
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

/-- 全称淘汰定理（B2）：取走势起点 `since` 时，内部反转支恒不可达，永不返回 `some .internalReversal`。 -/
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

/-- 全称淘汰定理（B3）：取前一枢起点 `prev.start` 时，内部反转支恒不可达，永不返回 `some .internalReversal`。 -/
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
        have hcd_false : (match (sameScope f.stage since h.length).reverse with
            | _ :: prev :: _ => ConsolDiv rule analyse depth prev.start h side spec mode
            | _ => false) = false := by
          cases hrev : (sameScope f.stage since h.length).reverse with
          | nil => rfl
          | cons z1 rest1 =>
            cases rest1 with
            | nil => rfl
            | cons prev rest2 =>
              have hlen := sameScope_prevStart_length_ge_two f.stage since h.length z1 prev rest2 hrev
              have hpair := consolWindowPair_of_length_ge_two f prev.start side hlen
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
          rw [hcd_false] at heq
          exact confirmedCaseSuffix_false_ne_internal rule analyse depth since h tail side spec mode g z heq

/-- 单调保留定理（B1 ⇒ B4）：主干现行版本返回 `some .internalReversal` 时，B4（`prev.stop`）也必返回 `some .internalReversal`。 -/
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

/-- 一致域定理：当倒数两枢紧邻无连接段（`prev.stop = z.start`）时，B1 与 B4 逐点相等。 -/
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

/-- 一致域定理：当在 `prev.stop` 下入枢窗不存在或不通过 `passes` 时，B1 与 B4 逐点相等。 -/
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

/-! ### 分歧见证：入枢窗内部反转（B4 返回 internalReversal，B1/B2/B3/B5 返回 none 或 reverseThird） -/

def ruleW : BlockRule.{0} where
  rank := fun _ _ _ _ _ => some 0
  confirmed := fun _ _ _ _ _ => true

def mkSeg2 (d : Dir) (lo hi en ex : ℚ) (f l : Nat)
    (hle : lo ≤ hi) (hfl : f ≤ l) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hle⟩ ⟨f, l, hfl⟩ en ex hen hex

-- 价格序列构造（上涨趋势，前枢 prev 覆盖段 0..2，核 [0,3]；连接段 b 为段 3：3->20（幅度 17）；
-- 末枢 B 覆盖段 4..6：20->15->19->16（核 [16,19]，无高于 19 的出核段！）；
-- 段 7 为末枢内部首次向上出核段：16->25（幅度 9 < 17，新高 25 > 20，无前次同侧出核故再离窗为空！）；
-- 延拓 1（[10]）：段 8 为 25->10（反向离开核 [16,19]，z' 延伸包含段 7、段 8，趋势完成）
-- 延拓 2（[10, 14]）：加段 9 为 10->14（反向回试不触核 [16,19]，构成反向第三类卖点！）
def hEntryPre : List ℚ := [0, 3, 0, 3, 20, 15, 19, 16, 25]
def hEntryExt1 : List ℚ := [0, 3, 0, 3, 20, 15, 19, 16, 25, 10]
def hEntryExt2 : List ℚ := [0, 3, 0, 3, 20, 15, 19, 16, 25, 10, 14]

def eS0 : Seg ℚ := mkSeg2 .up   0  3  0  3  0 1 (by decide) (by decide) (by decide) (by decide)
def eS1 : Seg ℚ := mkSeg2 .down 0  3  3  0  1 2 (by decide) (by decide) (by decide) (by decide)
def eS2 : Seg ℚ := mkSeg2 .up   0  3  0  3  2 3 (by decide) (by decide) (by decide) (by decide)
def eS3 : Seg ℚ := mkSeg2 .up   3  20 3  20 3 4 (by decide) (by decide) (by decide) (by decide)
def eS4 : Seg ℚ := mkSeg2 .down 15 20 20 15 4 5 (by decide) (by decide) (by decide) (by decide)
def eS5 : Seg ℚ := mkSeg2 .up   15 19 15 19 5 6 (by decide) (by decide) (by decide) (by decide)
def eS6 : Seg ℚ := mkSeg2 .down 16 19 19 16 6 7 (by decide) (by decide) (by decide) (by decide)
def eS7 : Seg ℚ := mkSeg2 .up   16 25 16 25 7 8 (by decide) (by decide) (by decide) (by decide)
def eS8 : Seg ℚ := mkSeg2 .down 10 25 25 10 8 9 (by decide) (by decide) (by decide) (by decide)
def eS9 : Seg ℚ := mkSeg2 .up   10 14 10 14 9 10 (by decide) (by decide) (by decide) (by decide)

def ePrev : Center ℚ := ⟨0, eS0, eS1, eS2, [], by decide, by simp⟩
def eZ    : Center ℚ := ⟨4, eS4, eS5, eS6, [], by decide, by simp⟩
def eZE   : Center ℚ := ⟨4, eS4, eS5, eS6, [eS7, eS8], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide⟩

def ePreSteps : List (Seg ℚ) := [eS0, eS1, eS2, eS3, eS4, eS5, eS6]
def eExt1Steps : List (Seg ℚ) := [eS0, eS1, eS2, eS3, eS4, eS5, eS6, eS7, eS8]
def eExt2Steps : List (Seg ℚ) := [eS0, eS1, eS2, eS3, eS4, eS5, eS6, eS7, eS8, eS9]

def ePreStage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := ePreSteps
  marks := [0]
  closingDir? := fun i => ePreSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg ePreSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [ePrev, eZ]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

def ePreFrame : DivFrame ruleW 0 hEntryPre where
  stage := ePreStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 7 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 7
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

def eFin1 : Finished eExt1Steps where
  first := 0
  stop := 9
  bounded := by decide
  centers := [ePrev, eZE]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 9 at hi
    have hh : i ≤ 6 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

def eExt1Stage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := eExt1Steps
  marks := [0, 9]
  closingDir? := fun i => eExt1Steps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg eExt1Steps[i.val]
    legal := by intro _ _; rfl
    completed := [eFin1]
    aligned := rfl
    centers := [ePrev, eZE]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 0
    originBounded := by decide
  }

def eExt1Frame : DivFrame ruleW 0 hEntryExt1 where
  stage := eExt1Stage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 9 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

def eFin2 : Finished eExt2Steps where
  first := 0
  stop := 10
  bounded := by decide
  centers := [ePrev, eZE]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 10 at hi
    have hh : i ≤ 7 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

def eExt2Stage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := eExt2Steps
  marks := [0, 10]
  closingDir? := fun i => eExt2Steps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg eExt2Steps[i.val]
    legal := by intro _ _; rfl
    completed := [eFin2]
    aligned := rfl
    centers := [ePrev, eZE]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 0
    originBounded := by decide
  }

def eExt2Frame : DivFrame ruleW 0 hEntryExt2 where
  stage := eExt2Stage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 10 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

def analyseEntry : DivAnalysis ruleW := fun k h =>
  if hk : k = 0 then
    if h1 : h = hEntryPre then some (hk ▸ h1 ▸ ePreFrame)
    else if h2 : h = hEntryExt1 then some (hk ▸ h2 ▸ eExt1Frame)
    else if h3 : h = hEntryExt2 then some (hk ▸ h3 ▸ eExt2Frame)
    else none
  else none

-- 入枢窗：前段为连接段 b=[3,4]（幅度 17），后段为离开段 c=[7,8]（幅度 9）
def entrySpec : ForceSpec :=
  ⟨⟨⟨3, 4, by decide⟩, ⟨7, 8, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 分歧见证 1（入枢窗内部反转，无三卖回试）：
B4（`prev.stop`）返回 `some .internalReversal`；
B1（主干 `z.start`）、B2（`since`）、B3（`prev.start`）、B5（`repeatOnly`）全部漏判为 `none`。 -/
theorem wit_b4_entry_internal_b1235_none :
    sameScope ePreStage ePrev.stop hEntryPre.length = [eZ] ∧
    (consolWindowPair ePreFrame ePrev.stop .up).1.isSome = true ∧
    (consolWindowPair ePreFrame ePrev.stop .up).2 = none ∧
    (consolWindowPair ePreFrame eZ.start .up) = (none, none) ∧
    confirmedCaseWith .prevStop   ruleW analyseEntry 0 0 hEntryPre [10] .up entrySpec .strict = some .internalReversal ∧
    confirmedCaseWith .zStart     ruleW analyseEntry 0 0 hEntryPre [10] .up entrySpec .strict = none ∧
    confirmedCaseWith .trendSince ruleW analyseEntry 0 0 hEntryPre [10] .up entrySpec .strict = none ∧
    confirmedCaseWith .prevStart  ruleW analyseEntry 0 0 hEntryPre [10] .up entrySpec .strict = none ∧
    confirmedCaseWith .repeatOnly ruleW analyseEntry 0 0 hEntryPre [10] .up entrySpec .strict = none := by
  decide +kernel

/-- 分歧见证 2（入枢窗内部反转后接反向三卖回试）：
B4（`prev.stop`）先捕获为 `some .internalReversal`；
B1（主干 `z.start`）、B2、B3、B5 因入枢窗失灵全部落入第三支 `some .reverseThird`！ -/
theorem wit_b4_internal_vs_b1235_reverseThird :
    confirmedCaseWith .prevStop   ruleW analyseEntry 0 0 hEntryPre [10, 14] .up entrySpec .strict = some .internalReversal ∧
    confirmedCaseWith .zStart     ruleW analyseEntry 0 0 hEntryPre [10, 14] .up entrySpec .strict = some .reverseThird ∧
    confirmedCaseWith .trendSince ruleW analyseEntry 0 0 hEntryPre [10, 14] .up entrySpec .strict = some .reverseThird ∧
    confirmedCaseWith .prevStart  ruleW analyseEntry 0 0 hEntryPre [10, 14] .up entrySpec .strict = some .reverseThird ∧
    confirmedCaseWith .repeatOnly ruleW analyseEntry 0 0 hEntryPre [10, 14] .up entrySpec .strict = some .reverseThird := by
  decide +kernel

-- 再离窗正例（复核 B1/B4/B5 一致且分离 B2/B3）
def hRepPre : List ℚ := [0, 3, 0, 3, 16, 20, 14, 24, 16, 25]
def hRepExt : List ℚ := [0, 3, 0, 3, 16, 20, 14, 24, 16, 25, 12]

def rS0 : Seg ℚ := mkSeg2 .up   0  3  0  3  0 1 (by decide) (by decide) (by decide) (by decide)
def rS1 : Seg ℚ := mkSeg2 .down 0  3  3  0  1 2 (by decide) (by decide) (by decide) (by decide)
def rS2 : Seg ℚ := mkSeg2 .up   0  3  0  3  2 3 (by decide) (by decide) (by decide) (by decide)
def rS3 : Seg ℚ := mkSeg2 .up   3  16 3  16 3 4 (by decide) (by decide) (by decide) (by decide)
def rS4 : Seg ℚ := mkSeg2 .up   16 20 16 20 4 5 (by decide) (by decide) (by decide) (by decide)
def rS5 : Seg ℚ := mkSeg2 .down 14 20 20 14 5 6 (by decide) (by decide) (by decide) (by decide)
def rS6 : Seg ℚ := mkSeg2 .up   14 24 14 24 6 7 (by decide) (by decide) (by decide) (by decide)
def rS7 : Seg ℚ := mkSeg2 .down 16 24 24 16 7 8 (by decide) (by decide) (by decide) (by decide)
def rS8 : Seg ℚ := mkSeg2 .up   16 25 16 25 8 9 (by decide) (by decide) (by decide) (by decide)
def rS9 : Seg ℚ := mkSeg2 .down 12 25 25 12 9 10 (by decide) (by decide) (by decide) (by decide)

def rPrev : Center ℚ := ⟨0, rS0, rS1, rS2, [], by decide, by simp⟩
def rZ    : Center ℚ := ⟨4, rS4, rS5, rS6, [], by decide, by simp⟩
def rZE   : Center ℚ := ⟨4, rS4, rS5, rS6, [rS7, rS8, rS9], by decide, by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> decide⟩

def rPreSteps : List (Seg ℚ) := [rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7]
def rExtSteps : List (Seg ℚ) := [rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9]

def rPreStage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := rPreSteps
  marks := [0]
  closingDir? := fun i => rPreSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg rPreSteps[i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [rPrev, rZ]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := by decide
  }

def rPreFrame : DivFrame ruleW 0 hRepPre where
  stage := rPreStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 8 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 8
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl (by decide)⟩

def rFin : Finished rExtSteps where
  first := 0
  stop := 10
  bounded := by decide
  centers := [rPrev, rZE]
  inside := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 10 at hi
    have hh : i ≤ 7 := by omega
    interval_cases i <;> revert seed <;> decide +kernel

def rExtStage : Decomposition ℚ where
  depth := 0
  rule := ruleW
  steps := rExtSteps
  marks := [0, 10]
  closingDir? := fun i => rExtSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg rExtSteps[i.val]
    legal := by intro _ _; rfl
    completed := [rFin]
    aligned := rfl
    centers := [rPrev, rZE]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    respectsCuts := by
      intro z hz j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hj
      rcases hz with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    accounts := by
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      rfl
    origin := 0
    originBounded := by decide
  }

def rExtFrame : DivFrame ruleW 0 hRepExt where
  stage := rExtStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 10 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; cases hj

def analyseRep : DivAnalysis ruleW := fun k h =>
  if hk : k = 0 then
    if h1 : h = hRepPre then some (hk ▸ h1 ▸ rPreFrame)
    else if h2 : h = hRepExt then some (hk ▸ h2 ▸ rExtFrame)
    else none
  else none

def repSpec : ForceSpec :=
  ⟨⟨⟨6, 7, by decide⟩, ⟨8, 9, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 分歧见证 3（再离窗正例）：B1、B4、B5 均返回 `some .internalReversal`，而 B2、B3 均失灵返回 `none`。 -/
theorem wit_repeat_b145_internal_b23_none :
    confirmedCaseWith .zStart     ruleW analyseRep 0 0 hRepPre [12] .up repSpec .strict = some .internalReversal ∧
    confirmedCaseWith .prevStop   ruleW analyseRep 0 0 hRepPre [12] .up repSpec .strict = some .internalReversal ∧
    confirmedCaseWith .repeatOnly ruleW analyseRep 0 0 hRepPre [12] .up repSpec .strict = some .internalReversal ∧
    confirmedCaseWith .trendSince ruleW analyseRep 0 0 hRepPre [12] .up repSpec .strict = none ∧
    confirmedCaseWith .prevStart  ruleW analyseRep 0 0 hRepPre [12] .up repSpec .strict = none := by
  decide +kernel

#print axioms confirmedCaseWith_zStart_eq
#print axioms sameScope_zStart_is_singleton
#print axioms sameScope_prevStop_is_singleton
#print axioms sameScope_prevStart_length_ge_two
#print axioms consolWindowPair_of_length_ge_two
#print axioms consolWindowPair_departure_eq_of_same_singleton
#print axioms consolWindowPair_zStart_entry_none
#print axioms confirmedCaseWith_zStart_eq_repeatOnly
#print axioms confirmedCaseWith_trendSince_never_internal
#print axioms confirmedCaseWith_prevStart_never_internal
#print axioms b1_internal_implies_b4_internal
#print axioms b1_eq_b4_when_adjacent_centers
#print axioms b1_eq_b4_when_entry_window_fails
#print axioms wit_b4_entry_internal_b1235_none
#print axioms wit_b4_internal_vs_b1235_reverseThird
#print axioms wit_repeat_b145_internal_b23_none

end Research2556.Part2
