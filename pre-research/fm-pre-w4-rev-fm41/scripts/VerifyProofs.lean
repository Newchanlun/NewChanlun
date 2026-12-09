import Chan.Defs.Dynamics.Divergence
import Chan.Defs.Path.History
import Chan.Defs.Limits.Liveness
import Chan.Proofs.SecondPointCandidatesCausality
import Chan.Proofs.DivergenceLimitsNestedRightEnd

namespace VerifyFM41Rev

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Defs.Limits
open Chan.Proofs.SecondPointCandidatesCausality

-- ============================================================
-- 1. 三条删除核验
-- ============================================================

/-- 删除 1：`divJudge_causal` 直接由基线 `divJudge_prefix_causal` 一项得出。 -/
theorem check_del_divJudge_causal (recipe : ForceRecipe) (mode : ForceCompareMode) :
    DivJudgeCausal recipe mode :=
  fun h₁ h₂ d z i j c hc hpre =>
    divJudge_prefix_causal recipe mode d z i j h₁ h₂ c hc hpre

/-- 删除 2：对任意类型与任意有限前缀谓词 `Q`，固定长度观测恒满足 `PrefixObservable`。 -/
theorem check_del_prefixObservable_any {P : Type*} (Q : List P → Prop) (n : Nat) :
    PrefixObservable (fun x : InfPath P => Q (prefixOf x n)) := by
  intro x hx
  refine ⟨n, fun y hy => ?_⟩
  dsimp only
  rw [hy]
  exact hx

/-- 删除 3：对任意类型与任意有限前缀谓词 `Q`，存在长度观测恒满足 `PrefixObservable`。 -/
theorem check_del_exists_prefixObservable_any {P : Type*} (Q : List P → Prop) :
    PrefixObservable (fun x : InfPath P => ∃ n, Q (prefixOf x n)) := by
  intro _ ⟨n, hx⟩
  refine ⟨n, fun y hy => ⟨n, ?_⟩⟩
  rw [hy]
  exact hx

-- ============================================================
-- 2. 替换 1：`divOnline_delayedCausal`（任意读数器按类型成立）
-- ============================================================

theorem check_delayedCausal_any {A B : Type*} (g : List A → B) :
    Chan.Defs.Path.DelayedCausal (fun (H : List A) (i : Nat) => g (H.take (i + 1))) 0 := by
  intro h i _
  simp [List.take_take]

theorem check_divOnline_delayedCausal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    Chan.Defs.Path.DelayedCausal
      (fun (H : List ℚ) (i : Nat) =>
        DivOnline rule analyse depth since (H.take (i + 1)) side spec mode) 0 :=
  check_delayedCausal_any (fun h => DivOnline rule analyse depth since h side spec mode)

-- ============================================================
-- 3. 辅助引理与追加两条：`trendDiv_later_first_lt_last`、`divergentExit_internalReversal_gates_disjoint`
-- ============================================================

private theorem ahead_irrefl (side : Dir) (x : ℚ) : ahead side x x = false := by
  cases side <;> simp [ahead]

private theorem progresses_implies_first_lt_last (h : List ℚ) (w : Span) (side : Dir)
    (hp : progresses h w side = true) : w.first < w.last := by
  unfold progresses at hp
  cases h1 : h[w.first]? with
  | none => simp [h1] at hp
  | some p =>
    cases h2 : h[w.last]? with
    | none => simp [h1, h2] at hp
    | some q =>
      simp only [h1, h2] at hp
      have hne : w.first ≠ w.last := by
        intro heq
        rw [heq, h2] at h1
        injection h1 with hpq
        subst hpq
        rw [ahead_irrefl] at hp
        exact Bool.noConfusion hp
      exact Nat.lt_of_le_of_ne w.ordered hne

private theorem trendWindowOfDecomp_later {d : Decomposition ℚ} {prev z : Center ℚ} {c : Span}
    {w : ForceWindow} (h : trendWindowOfDecomp? d prev z c = some w) : w.later = c := by
  unfold trendWindowOfDecomp? DivGeometry.window? at h
  simp only [bind, Option.bind] at h
  cases h1 : (guard (prev.stop < z.start) : Option Unit) with
  | none => simp [h1] at h
  | some u =>
    rw [h1] at h; dsimp only at h
    cases h2 : d.steps[prev.stop]? with
    | none => simp [h2] at h
    | some fb =>
      rw [h2] at h; dsimp only at h
      cases h3 : d.steps[z.start - 1]? with
      | none => simp [h3] at h
      | some lb =>
        rw [h3] at h; dsimp only at h
        cases h4 : span? fb.source.first lb.source.last with
        | none => simp [h4] at h
        | some b =>
          rw [h4] at h; dsimp only at h
          split at h
          · injection h with hEq; subst hEq; rfl
          · simp at h

private theorem trendWindow_extract {r : BlockRule.{0}} {k : Nat} {h : List ℚ}
    {f : DivFrame r k h} {since : Nat} {side : Dir} {w : ForceWindow}
    (htw : trendWindow? f since side = some w) :
    ∃ z now,
      (sameScope f.stage since h.length).getLast? = some z ∧
      h.getLast? = some now ∧
      progresses h w.later side = true ∧
      ahead side now (edge side z.core) = true := by
  unfold trendWindow? at htw
  simp only [bind, Option.bind] at htw
  cases h0 : (guard (trendSide side (sameScope f.stage since h.length) = true) : Option Unit) with
  | none => simp [h0] at htw
  | some u =>
    rw [h0] at htw; dsimp only at htw
    cases hrev : (sameScope f.stage since h.length).reverse with
    | nil => simp [hrev] at htw
    | cons z tail1 =>
      cases tail1 with
      | nil => simp [hrev] at htw
      | cons prev rest =>
        rw [hrev] at htw; dsimp only at htw
        cases ho : f.opened with
        | none => simp [ho] at htw
        | some openAt =>
          rw [ho] at htw; dsimp only at htw
          cases hc : span? ((f.stage.steps[z.stop]?.map (·.source.first)).getD openAt) (h.length - 1) with
          | none => simp [hc] at htw
          | some c =>
            rw [hc] at htw; dsimp only at htw
            cases htd : trendWindowOfDecomp? f.stage prev z c with
            | none => simp [htd] at htw
            | some w' =>
              rw [htd] at htw; dsimp only at htw
              cases hnow : h.getLast? with
              | none => simp [hnow] at htw
              | some now =>
                rw [hnow] at htw; dsimp only at htw
                by_cases hcond : (progresses h w'.earlier side && progresses h c side &&
                    ahead side now (edge side z.core)) = true
                · simp only [guard, hcond, ↓reduceIte, pure] at htw
                  injection htw with hwEq
                  subst hwEq
                  simp only [Bool.and_eq_true] at hcond
                  have hgl : (sameScope f.stage since h.length).getLast? = some z := by
                    rw [← List.head?_reverse, hrev]; rfl
                  have hwlat : w'.later = c := trendWindowOfDecomp_later htd
                  exact ⟨z, now, hgl, rfl, hwlat ▸ hcond.1.2, hcond.2⟩
                · simp only [guard, hcond] at htw
                  simp at htw

theorem check_trendDiv_later_first_lt_last (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    spec.window.later.first < spec.window.later.last := by
  unfold TrendDiv at ht
  cases hf : analyse depth h with
  | none => simp [hf] at ht
  | some f =>
    rw [hf] at ht; simp only [Option.any_some] at ht
    cases htw : trendWindow? f since side with
    | none => simp [htw] at ht
    | some w =>
      rw [htw] at ht; simp only [Option.any_some] at ht
      unfold passes matchesWindow at ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      have hlat : spec.window.later = w.later := ht.1.1.1.2
      obtain ⟨_, _, _, _, hprog, _⟩ := trendWindow_extract htw
      rw [hlat]
      exact progresses_implies_first_lt_last h w.later side hprog

theorem check_divergentExit_internalReversal_gates_disjoint (rule : BlockRule.{0})
    (analyse : DivAnalysis rule) (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (endZ : Nat)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    ¬ (endZ ≤ spec.window.later.first ∧ spec.window.later.last ≤ endZ) := by
  have hlt := check_trendDiv_later_first_lt_last rule analyse depth since h side spec mode ht
  omega

-- ============================================================
-- 4. 替换 2：`divOnline_two_way_extension`（完整内核证明）
-- ============================================================

private theorem touches_edge (z : Center ℚ) (side : Dir) : touches z (edge side z.core) = true := by
  cases side <;> simp [touches, edge, z.core.ordered]

private theorem list_min_le_mem : ∀ {xs : List ℚ} {mn x : ℚ},
    xs.min? = some mn → x ∈ xs → mn ≤ x
  | [], _, _, h, _ => by simp at h
  | [a], mn, x, h, hx => by
    simp only [List.min?_cons, Option.elim, Option.some.injEq] at h
    subst h
    have := List.mem_singleton.mp hx
    subst this
    exact le_refl _
  | a :: b :: rest, mn, x, h, hx => by
    rw [List.min?_cons] at h
    cases htail : (b :: rest).min? with
    | none =>
      have : (b :: rest) ≠ [] := by simp
      exact False.elim (List.min?_eq_none_iff.mp htail |> this)
    | some m =>
      rw [htail] at h
      simp only [Option.elim, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (list_min_le_mem htail hmem)

private theorem list_mem_le_max : ∀ {xs : List ℚ} {mx x : ℚ},
    xs.max? = some mx → x ∈ xs → x ≤ mx
  | [], _, _, h, _ => by simp at h
  | [a], mx, x, h, hx => by
    simp only [List.max?_cons, Option.elim, Option.some.injEq] at h
    subst h
    have := List.mem_singleton.mp hx
    subst this
    exact le_refl _
  | a :: b :: rest, mx, x, h, hx => by
    rw [List.max?_cons] at h
    cases htail : (b :: rest).max? with
    | none =>
      have : (b :: rest) ≠ [] := by simp
      exact False.elim (List.max?_eq_none_iff.mp htail |> this)
    | some m =>
      rw [htail] at h
      simp only [Option.elim, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (list_mem_le_max htail hmem) (le_max_right _ _)

private theorem mem_samples_last (h : List ℚ) (w : Span) (hlen : w.last < h.length) (now : ℚ)
    (hlast : w.last + 1 = h.length) (hnow : h.getLast? = some now) :
    now ∈ samples h w := by
  have hne : h ≠ [] := by
    intro hemp; subst hemp; simp at hlen
  have hnow_eq : h[h.length - 1]'(by omega) = now := by
    rw [List.getLast?_eq_some_getLast hne] at hnow
    injection hnow with hq
    rw [← hq, List.getLast_eq_getElem]
  unfold samples
  rw [List.extract_eq_take_drop]
  rw [List.mem_iff_getElem]
  have hord := w.ordered
  refine ⟨w.last - w.first, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]
    omega
  · rw [List.getElem_take, List.getElem_drop]
    have hidx : w.first + (w.last - w.first) = h.length - 1 := by omega
    simp only [hidx]
    exact hnow_eq

private theorem bounds_mem_le_max {h : List ℚ} {w : Span} {lo hi x : ℚ}
    (hb : bounds? h w = some (lo, hi)) (hx : x ∈ samples h w) : lo ≤ x ∧ x ≤ hi := by
  unfold bounds? at hb
  by_cases hge : w.last ≥ h.length
  · simp [hge] at hb
  · simp only [hge, ↓reduceIte, bind, Option.bind] at hb
    cases hmin : (samples h w).min? with
    | none => simp [hmin] at hb
    | some mn =>
      rw [hmin] at hb; dsimp only at hb
      cases hmax : (samples h w).max? with
      | none => simp [hmax] at hb
      | some mx =>
        rw [hmax] at hb
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨list_min_le_mem hmin hx, list_mem_le_max hmax hx⟩

private theorem not_ahead_edge_cap (side : Dir) (z : Center ℚ) (now : ℚ) (lo hi : ℚ)
    (hahead : ahead side now (edge side z.core) = true)
    (hin : lo ≤ now ∧ now ≤ hi) :
    !ahead side (edge side z.core) (extremum side (lo, hi)) = true := by
  cases side
  · unfold ahead edge at hahead
    unfold ahead edge extremum
    have hlt : z.core.hi < now := of_decide_eq_true hahead
    have hle : z.core.hi ≤ hi := le_trans (le_of_lt hlt) hin.2
    have hnot : ¬ (hi < z.core.hi) := not_lt.mpr hle
    simp [hnot]
  · unfold ahead edge at hahead
    unfold ahead edge extremum
    have hlt : now < z.core.lo := of_decide_eq_true hahead
    have hle : lo ≤ z.core.lo := le_trans hin.1 (le_of_lt hlt)
    have hnot : ¬ (z.core.lo < lo) := not_lt.mpr hle
    simp [hnot]

private theorem divOnline_extract_frame_last_center
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ) (now : ℚ) (limits : ℚ × ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      h.getLast? = some now ∧
      ahead side now (edge side z.core) = true ∧
      bounds? h spec.window.later = some limits ∧
      spec.window.later.last + 1 = h.length := by
  have hseg : DivSegment rule analyse depth since h side spec mode spec.window.later = true := by
    simp [DivSegment, hon]
  have ⟨_, hlast⟩ :=
    Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now
      rule analyse depth since h side spec mode spec.window.later hseg
  unfold DivOnline TrendDiv ConsolDiv at hon
  simp only [Bool.or_eq_true] at hon
  rcases hon with ht | hc
  · cases hf : analyse depth h with
    | none => simp [hf] at ht
    | some f =>
      rw [hf] at ht; simp only [Option.any_some] at ht
      cases htw : trendWindow? f since side with
      | none => simp [htw] at ht
      | some w =>
        rw [htw] at ht; simp only [Option.any_some] at ht
        unfold passes matchesWindow MakesNewExtreme at ht
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        have hlat : spec.window.later = w.later := ht.1.1.1.2
        have hb_some : ∃ lim, bounds? h spec.window.later = some lim := by
          rw [hlat]
          have hmne := ht.1.2
          cases hba : bounds? h w.earlier <;> cases hbc : bounds? h w.later <;> simp_all
        obtain ⟨limits, hblim⟩ := hb_some
        obtain ⟨z, now, hgl, hnow, _, hahead⟩ := trendWindow_extract htw
        exact ⟨f, z, now, limits, rfl, hgl, hnow, hahead, hblim, hlast⟩
  · cases hf : analyse depth h with
    | none => simp [hf] at hc
    | some f =>
      rw [hf] at hc; simp only [Option.any_some] at hc
      rw [List.any_eq_true] at hc
      obtain ⟨w, hwmem, hpass⟩ := hc
      unfold passes matchesWindow MakesNewExtreme at hpass
      simp only [Bool.and_eq_true, beq_iff_eq] at hpass
      have hlat : spec.window.later = w.later := hpass.1.1.1.2
      have hb_some : ∃ lim, bounds? h spec.window.later = some lim := by
        rw [hlat]
        have hmne := hpass.1.2
        cases hba : bounds? h w.earlier <;> cases hbc : bounds? h w.later <;> simp_all
      obtain ⟨limits, hblim⟩ := hb_some
      unfold consolWindows consolWindowPair at hwmem
      simp only [Id.run, pure] at hwmem
      cases hsc : sameScope f.stage since h.length with
      | nil => simp [hsc] at hwmem
      | cons z zs =>
        cases zs with
        | cons z2 zs2 => simp [hsc] at hwmem
        | nil =>
          simp only [hsc] at hwmem
          cases ho : f.opened with
          | none => simp [ho] at hwmem
          | some j =>
            rw [ho] at hwmem; dsimp only at hwmem
            cases hcs : span? j (h.length - 1) with
            | none => simp [hcs] at hwmem
            | some c =>
              rw [hcs] at hwmem; dsimp only at hwmem
              cases hbc : bounds? h c with
              | none => simp [hbc] at hwmem
              | some pq =>
                rw [hbc] at hwmem; dsimp only at hwmem
                cases hnow : h.getLast? with
                | none => simp [hnow] at hwmem
                | some now =>
                  rw [hnow] at hwmem; dsimp only at hwmem
                  by_cases hcond : (progresses h c side && ahead side now (edge side z.core) &&
                    (decide (pq.1 ≤ z.core.hi ∧ z.core.lo ≤ pq.2) ||
                      f.stage.steps.getLast?.any fun prev => decide (overlaps z.core prev.range))) = true
                  · simp only [Bool.and_eq_true] at hcond
                    have hgl : (sameScope f.stage since h.length).getLast? = some z := by
                      rw [hsc]; rfl
                    exact ⟨f, z, now, limits, rfl, hgl, rfl, hcond.1.2, hblim, hlast⟩
                  · rw [ite_eq_right_iff.mpr (fun hc => False.elim (hcond hc))] at hwmem
                    simp at hwmem

theorem check_divOnline_two_way_extension (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      (∃ tail₁ : List ℚ, tail₁ ≠ [] ∧ tail₁.all (touches z) = true ∧
        DivTouchedCore rule analyse depth since h tail₁ side spec mode = true) ∧
      (∀ m : Nat, ∃ tail₂ : List ℚ, tail₂.length = m ∧
        tail₂.all (fun p => ahead side p (edge side z.core)) = true ∧
        ∀ n, DivConfirmed rule analyse depth since h (tail₂.take n) side spec mode = false) := by
  obtain ⟨f, z, now, limits, hf, hgl, hnow, hahead, hblim, hlast⟩ :=
    divOnline_extract_frame_last_center rule analyse depth since h side spec mode hon
  refine ⟨f, z, hf, hgl, ?_, ?_⟩
  · refine ⟨[edge side z.core], by simp, by simp [touches_edge], ?_⟩
    unfold DivTouchedCore DivGeometry.confirmedBy
    rw [hon, hf, hblim]
    dsimp only
    rw [hgl]
    simp only [Bool.true_and, Option.any_some, List.any_cons, List.any_nil, Bool.or_false,
      List.all_cons, List.all_nil, Bool.and_true, touches_edge]
    have hmem := mem_samples_last h spec.window.later (by omega) now hlast hnow
    have hin := bounds_mem_le_max hblim hmem
    exact not_ahead_edge_cap side z now limits.1 limits.2 hahead hin
  · intro m
    refine ⟨List.replicate m now, List.length_replicate, ?_, ?_⟩
    · rw [List.all_eq_true]
      intro p hp
      rw [List.mem_replicate] at hp
      rw [hp.2]
      exact hahead
    · intro n
      unfold DivConfirmed DivCrossedCore DivGeometry.confirmedBy
      rw [hon, hf, hblim]
      dsimp only
      rw [hgl]
      simp only [Bool.true_and, Option.any_some, Bool.and_eq_false_iff]
      left
      rw [List.any_eq_false]
      intro p hp
      have hp' := List.mem_of_mem_take hp
      rw [List.mem_replicate] at hp'
      rw [hp'.2, hahead]
      simp

#print axioms check_del_divJudge_causal
#print axioms check_del_prefixObservable_any
#print axioms check_del_exists_prefixObservable_any
#print axioms check_divOnline_delayedCausal
#print axioms check_trendDiv_later_first_lt_last
#print axioms check_divergentExit_internalReversal_gates_disjoint
#print axioms check_divOnline_two_way_extension

end VerifyFM41Rev
