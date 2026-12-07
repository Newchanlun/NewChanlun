module

public import Chan.Proofs.SecondPointCandidatesDefs

/-!
# #2597 二类买卖点候选入口的一致域、组合分域、回试门界线与阶段互斥定理（Refs #2604）

本模块收纳 19 条一般性定理：

1. 研究稿 `Structure.lean` 第三节（9 条）：一类点蕴含关系（`firstPoint_implies_completedTurnNoDiv`、
   `firstPoint_implies_localTurnAnchor`、`firstPoint_implies_recent_some`），以及在
   `firstPoint d judge side (cut - 2) = true` 等充分前提下 `cfgC6`、`cfgC5a`、`cfgC3`、
   `cfgC4a`、`cfgC2aPos` 与主干 `Chan.Defs.Signal.secondStrength?` 逐点相等的充分一致域定理，
   加上组合入口在主干非空时的保值定理 `secondStrengthCombined_eq_main_of_some`。
   上述等式为充分条件，不主张充要或全域相等，且一类点为真时两端也可能同为空
   （见 `ChanTest.Fm2597AuditCandidatesWitnesses.noneEvenAfterFirst`）。
2. 独审 `Compatibility2597.lean`（2 条）：`combinedOnFirst` 证在 `ℚ` 上对研究稿参数族的每个配置，
   本级一类点为真时组合入口与主干整个 `Option` 相等（含空值）；`combinedPartition` 证组合入口等于
   按 `cut - 2` 处本级一类点真假分域。两条结论针对当前研究参数族，不能直接推广到独审补出的新锚族。
3. 独审 `Gates2597.lean`（2 条）：`c4aRejectsBreak` 证任意宇宙线序价格上，只要可读到锚前段与回试段
   价格且回试末价严格突破锚端末价，`cfgC4a` 必返回 `none`；`c5aFiltersC6` 证在相同可读域上，
   `cfgC5a` 等于以回试析取过滤 `cfgC6`。
4. 研究稿 `Structure.lean` 第四节（6 条）：带 `PhasePolicy.requireTransition` 的候选返回真必处于
   `.transition` 阶段，从而在同一分解、同一切点上与任意方向的 `thirdPoint` 与 `oscillationPoint` 互斥
   （此为阶段门推论，不排除跨观察起点或跨账重合）；以及 `d.depth = 0` 时 `cfgC2a`、`cfgC2aPos`、
   `cfgC2b` 恒返回 `none`（仅针对此接口的 `small < d.depth` 条件，不据此推论原文分笔无二卖）。
-/

public section

namespace Chan.Proofs.SecondPointCandidatesAgreement

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.SecondPointCandidatesDefs

universe u

section AgreementWithMain

variable {P : Type u} [LinearOrder P]

/-- 来源研究稿 `Research2597/Structure.lean`（`firstPoint_implies_completedTurnNoDiv`）。
`Chan.Defs.Signal.firstPoint` 为真蕴含候选 C3 锚 `completedTurnNoDiv` 为真。 -/
theorem firstPoint_implies_completedTurnNoDiv (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) (h : firstPoint d judge side cut = true) :
    completedTurnNoDiv d side cut = true := by
  unfold firstPoint at h
  unfold completedTurnNoDiv
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [List.any_eq_true] at h ⊢
  rcases h.2 with ⟨b, hb, hcond⟩
  refine ⟨b, hb, ?_⟩
  simp only [Bool.and_eq_true] at hcond ⊢
  refine ⟨hcond.1, ?_⟩
  have h2 := hcond.2
  cases hrev : b.centers.reverse with
  | nil => simp [hrev] at h2
  | cons z rest =>
    cases rest with
    | nil => simp [hrev] at h2
    | cons prev _ =>
      cases hcl : d.closingDir? (cut - 1) with
      | none => simp [hrev, hcl] at h2
      | some closing =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hrev, hcl, hp] at h2
        | some pr =>
          rcases pr with ⟨_, lastPrice⟩
          simp only [hrev, hcl, hp, Bool.and_eq_true] at h2 ⊢
          exact ⟨h2.1.1, h2.1.2⟩

/-- 来源研究稿 `Research2597/Structure.lean`（`firstPoint_implies_localTurnAnchor`）。
在 `3 ≤ cut` 且 `firstPoint d judge side (cut - 2) = true` 条件下，候选 C5 / C6 局部锚 `localTurnAnchor` 为真。 -/
theorem firstPoint_implies_localTurnAnchor (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) (hcut : 3 ≤ cut) (h : firstPoint d judge side (cut - 2) = true) :
    localTurnAnchor d side cut = true := by
  unfold firstPoint at h
  simp only [Bool.and_eq_true, List.any_eq_true] at h
  rcases h.2 with ⟨b, _, _, h2⟩
  have hsub : cut - 2 - 1 = cut - 3 := by omega
  rw [hsub] at h2
  unfold localTurnAnchor
  have hnotlt : ¬ cut < 3 := by omega
  simp only [hnotlt, ↓reduceIte]
  cases hrev : b.centers.reverse with
  | nil => simp [hrev] at h2
  | cons z rest =>
    cases rest with
    | nil => simp [hrev] at h2
    | cons prev _ =>
      cases hcl : d.closingDir? (cut - 3) with
      | none => simp [hrev, hcl] at h2
      | some closing =>
        cases hp : d.prices? (cut - 3) with
        | none => simp [hrev, hcl, hp] at h2
        | some pr =>
          rcases pr with ⟨_, lastPrice⟩
          simp only [hrev, hcl, hp, Bool.and_eq_true, decide_eq_true_eq] at h2
          simp [h2.1.1.2.2]

/-- 来源研究稿 `Research2597/Structure.lean`（`firstPoint_implies_recent_some`）。
`firstPoint d judge side cut = true` 蕴含 `d.recent 0 cut` 非空。 -/
theorem firstPoint_implies_recent_some (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) (h : firstPoint d judge side cut = true) :
    (d.recent 0 cut).isSome = true := by
  unfold firstPoint at h
  simp only [Bool.and_eq_true, List.any_eq_true] at h
  rcases h.2 with ⟨b, hb, _, h2⟩
  cases hrev : b.centers.reverse with
  | nil => simp [hrev] at h2
  | cons z rest =>
    cases rest with
    | nil => simp [hrev] at h2
    | cons prev _ =>
      cases hcl : d.closingDir? (cut - 1) with
      | none => simp [hrev, hcl] at h2
      | some closing =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hrev, hcl, hp] at h2
        | some pr =>
          rcases pr with ⟨_, lastPrice⟩
          simp only [hrev, hcl, hp, Bool.and_eq_true, decide_eq_true_eq] at h2
          have hzMemB : z ∈ b.centers := by
            have : z ∈ b.centers.reverse := by rw [hrev]; exact List.mem_cons_self
            exact List.mem_reverse.mp this
          have hacc := d.ledger.accounts b hb
          have hzMem : z ∈ d.ledger.centers := by
            rw [← hacc] at hzMemB
            exact (List.mem_filter.mp hzMemB).1
          have hzStop : z.start + 3 ≤ z.stop := by
            unfold Center.stop Center.cover
            simp only [List.length_cons]
            omega
          have hzCut : z.start + 3 ≤ cut := by omega
          unfold Decomposition.recent
          have hne : (d.ledger.centers.filter fun w => decide (0 ≤ w.start ∧ w.start + 3 ≤ cut)) ≠ [] := by
            intro hem
            have : z ∈ d.ledger.centers.filter (fun w => decide (0 ≤ w.start ∧ w.start + 3 ≤ cut)) :=
              List.mem_filter.mpr ⟨hzMem, by simp [hzCut]⟩
            rw [hem] at this
            simp at this
          cases hf : d.ledger.centers.filter (fun w => decide (0 ≤ w.start ∧ w.start + 3 ≤ cut)) with
          | nil => exact False.elim (hne hf)
          | cons hd tl => simp [List.getLast?_cons]

/-- 来源研究稿 `Research2597/Structure.lean`（`c6_eq_main_of_firstPoint`）。
在宇宙 0 线序价格上，当 `firstPoint d judge side (cut - 2) = true` 时，
对任意 `consol` 与 `subCtx?`，`cfgC6` 与主干 `Chan.Defs.Signal.secondStrength?` 的 `Option` 结果相等（可同为空）。
本定理给出充分一致域，不主张全域相等。 -/
theorem c6_eq_main_of_firstPoint {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (consol : RetestConsolJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side : Dir) (cut : Nat)
    (hfp : firstPoint d judge side (cut - 2) = true) :
    secondStrengthCore cfgC6 d judge consol subCtx? side cut =
    secondStrength? d judge side cut := by
  rw [← c0_eq_main d judge consol subCtx? side cut]
  by_cases hcut : cut < 3
  · simp [secondStrengthCore, cfgC6, cfgC0, hcut]
  · have hloc : localTurnAnchor d side cut = true :=
      firstPoint_implies_localTurnAnchor d judge side cut (by omega) hfp
    have hrec : (d.recent 0 (cut - 2)).isSome = true :=
      firstPoint_implies_recent_some d judge side (cut - 2) hfp
    unfold secondStrengthCore cfgC6 cfgC0 evalCoreAnchor evalPhase evalRetest classifySecondStrength
    simp only [hcut, hfp, hloc]
    cases hph : (phaseAt d cut == some .transition) with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases d.steps[cut - 2]? with
      | none => rfl
      | some rebound =>
        cases d.steps[cut - 1]? with
        | none => rfl
        | some test =>
          cases d.prices? (cut - 3) with
          | none => rfl
          | some p1 =>
            cases d.prices? (cut - 1) with
            | none => rfl
            | some p2 =>
              by_cases hdir : (rebound.dir != side || test.dir != side.flip) = true
              · simp only [hdir, ↓reduceIte]
              · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
                cases hz : d.recent 0 (cut - 2) with
                | none => rw [hz] at hrec; simp at hrec
                | some z => rfl

/-- 来源研究稿 `Research2597/Structure.lean`（`c5a_eq_main_of_firstPoint_and_retest`）。
在宇宙 0 线序价格上，当 `firstPoint d judge side (cut - 2) = true` 且所取两端价格满足复合回试门 `hret` 时，
`cfgC5a` 与主干 `Chan.Defs.Signal.secondStrength?` 相等。此为充分一致条件，非充要刻画。 -/
theorem c5a_eq_main_of_firstPoint_and_retest {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (consol : RetestConsolJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side : Dir) (cut : Nat)
    (hfp : firstPoint d judge side (cut - 2) = true)
    (hret : ∀ e1 firstPrice e2 secondPrice,
      d.prices? (cut - 3) = some (e1, firstPrice) →
      d.prices? (cut - 1) = some (e2, secondPrice) →
      (!ahead side.flip secondPrice firstPrice || consol d side (cut - 3) (cut - 1)) = true) :
    secondStrengthCore cfgC5a d judge consol subCtx? side cut =
    secondStrength? d judge side cut := by
  rw [← c6_eq_main_of_firstPoint d judge consol subCtx? side cut hfp]
  unfold secondStrengthCore cfgC5a cfgC6 evalCoreAnchor evalPhase evalRetest
  by_cases htop : (decide (cut < 3) || !localTurnAnchor d side cut || !(phaseAt d cut == some .transition)) = true
  · simp [htop]
  · simp only [htop, Bool.false_eq_true, ↓reduceIte]
    cases d.steps[cut - 2]? with
    | none => rfl
    | some rebound =>
      cases d.steps[cut - 1]? with
      | none => rfl
      | some test =>
        cases hp1 : d.prices? (cut - 3) with
        | none => rfl
        | some p1 =>
          rcases p1 with ⟨e1, firstPrice⟩
          cases hp2 : d.prices? (cut - 1) with
          | none => rfl
          | some p2 =>
            rcases p2 with ⟨e2, secondPrice⟩
            by_cases hdir : (rebound.dir != side || test.dir != side.flip) = true
            · simp [hdir]
            · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
              have hr := hret e1 firstPrice e2 secondPrice hp1 hp2
              simp [hr]

/-- 来源研究稿 `Research2597/Structure.lean`（`c3_eq_main_of_firstPoint_and_retest`）。
在宇宙 0 线序价格上，当 `firstPoint d judge side (cut - 2) = true` 且所取两端价格满足复合回试门 `hret` 时，
`cfgC3` 与主干 `Chan.Defs.Signal.secondStrength?` 相等。此为充分一致条件，非充要刻画。 -/
theorem c3_eq_main_of_firstPoint_and_retest {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (consol : RetestConsolJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side : Dir) (cut : Nat)
    (hfp : firstPoint d judge side (cut - 2) = true)
    (hret : ∀ e1 firstPrice e2 secondPrice,
      d.prices? (cut - 3) = some (e1, firstPrice) →
      d.prices? (cut - 1) = some (e2, secondPrice) →
      (!ahead side.flip secondPrice firstPrice || consol d side (cut - 3) (cut - 1)) = true) :
    secondStrengthCore cfgC3 d judge consol subCtx? side cut =
    secondStrength? d judge side cut := by
  rw [← c0_eq_main d judge consol subCtx? side cut]
  have hc3 : completedTurnNoDiv d side (cut - 2) = true :=
    firstPoint_implies_completedTurnNoDiv d judge side (cut - 2) hfp
  unfold secondStrengthCore cfgC3 cfgC0 evalCoreAnchor evalPhase evalRetest
  simp only [hfp, hc3]
  by_cases htop : (decide (cut < 3) || !true || !(phaseAt d cut == some .transition)) = true
  · simp only [htop, ↓reduceIte]
  · simp only [htop, Bool.false_eq_true, ↓reduceIte]
    cases d.steps[cut - 2]? with
    | none => rfl
    | some rebound =>
      cases d.steps[cut - 1]? with
      | none => rfl
      | some test =>
        cases hp1 : d.prices? (cut - 3) with
        | none => rfl
        | some p1 =>
          rcases p1 with ⟨e1, firstPrice⟩
          cases hp2 : d.prices? (cut - 1) with
          | none => rfl
          | some p2 =>
            rcases p2 with ⟨e2, secondPrice⟩
            by_cases hdir : (rebound.dir != side || test.dir != side.flip) = true
            · simp only [hdir, ↓reduceIte]
            · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
              have hr := hret e1 firstPrice e2 secondPrice hp1 hp2
              simp [hr]

/-- 来源研究稿 `Research2597/Structure.lean`（`c4a_eq_main_of_firstPoint_and_pullback`）。
在宇宙 0 线序价格上，当 `firstPoint d judge side (cut - 2) = true`、`morphPullbackAnchor d side cut = true`
且所取两端价格不创新极值（`hnb`）时，`cfgC4a` 与主干 `Chan.Defs.Signal.secondStrength?` 相等。此为充分一致条件。 -/
theorem c4a_eq_main_of_firstPoint_and_pullback {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (consol : RetestConsolJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side : Dir) (cut : Nat)
    (hfp : firstPoint d judge side (cut - 2) = true)
    (hpull : morphPullbackAnchor d side cut = true)
    (hnb : ∀ e1 firstPrice e2 secondPrice,
      d.prices? (cut - 3) = some (e1, firstPrice) →
      d.prices? (cut - 1) = some (e2, secondPrice) →
      ahead side.flip secondPrice firstPrice = false) :
    secondStrengthCore cfgC4a d judge consol subCtx? side cut =
    secondStrength? d judge side cut := by
  rw [← c0_eq_main d judge consol subCtx? side cut]
  unfold secondStrengthCore cfgC4a cfgC0 evalCoreAnchor evalPhase evalRetest
  simp only [hfp, hpull]
  by_cases htop : (decide (cut < 3) || !true || !(phaseAt d cut == some .transition)) = true
  · simp only [htop, ↓reduceIte]
  · simp only [htop, Bool.false_eq_true, ↓reduceIte]
    cases d.steps[cut - 2]? with
    | none => rfl
    | some rebound =>
      cases d.steps[cut - 1]? with
      | none => rfl
      | some test =>
        cases hp1 : d.prices? (cut - 3) with
        | none => rfl
        | some p1 =>
          rcases p1 with ⟨e1, firstPrice⟩
          cases hp2 : d.prices? (cut - 1) with
          | none => rfl
          | some p2 =>
            rcases p2 with ⟨e2, secondPrice⟩
            by_cases hdir : (rebound.dir != side || test.dir != side.flip) = true
            · simp only [hdir, ↓reduceIte]
            · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
              have hr := hnb e1 firstPrice e2 secondPrice hp1 hp2
              simp [hr]

/-- 来源研究稿 `Research2597/Structure.lean`（`c2aPos_eq_main_of_firstPoint_and_subFirst`）。
在宇宙 0 线序价格上，当 `firstPoint d judge side (cut - 2) = true` 且 `subFirstAnchor d ctx side cut = true` 时，
`cfgC2aPos` 与主干 `Chan.Defs.Signal.secondStrength?` 相等。此为充分一致条件。 -/
theorem c2aPos_eq_main_of_firstPoint_and_subFirst {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (consol : RetestConsolJudge P)
    (ctx : SubFirstCtx P) (side : Dir) (cut : Nat)
    (hfp : firstPoint d judge side (cut - 2) = true)
    (hsub : subFirstAnchor d ctx side cut = true) :
    secondStrengthCore cfgC2aPos d judge consol (some ctx) side cut =
    secondStrength? d judge side cut := by
  rw [← c0_eq_main d judge consol (some ctx) side cut]
  have hrec : (d.recent 0 (cut - 2)).isSome = true :=
    firstPoint_implies_recent_some d judge side (cut - 2) hfp
  unfold secondStrengthCore cfgC2aPos cfgC0 evalCoreAnchor evalPhase evalRetest classifySecondStrength
  simp only [hfp, hsub]
  by_cases htop : (decide (cut < 3) || !true || !(phaseAt d cut == some .transition)) = true
  · simp only [htop, ↓reduceIte]
  · simp only [htop, Bool.false_eq_true, ↓reduceIte]
    cases d.steps[cut - 2]? with
    | none => rfl
    | some rebound =>
      cases d.steps[cut - 1]? with
      | none => rfl
      | some test =>
        cases d.prices? (cut - 3) with
        | none => rfl
        | some p1 =>
          cases d.prices? (cut - 1) with
          | none => rfl
          | some p2 =>
            by_cases hdir : (rebound.dir != side || test.dir != side.flip) = true
            · simp only [hdir, ↓reduceIte]
            · simp only [hdir, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
              cases hz : d.recent 0 (cut - 2) with
              | none => rw [hz] at hrec; simp at hrec
              | some z => rfl

/-- 来源研究稿 `Research2597/Structure.lean`（`secondStrengthCombined_eq_main_of_some`）。
在 `ℚ` 上当主干 `Chan.Defs.Signal.secondStrength?` 返回 `some s` 时，
组合入口 `secondStrengthCombined altCfg` 保持返回 `some s`。 -/
theorem secondStrengthCombined_eq_main_of_some (altCfg : SecondConfig) (d : Decomposition ℚ)
    (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat) (s : SecondStrength)
    (hm : secondStrength? d judge side cut = some s) :
    secondStrengthCombined altCfg d judge consol subCtx? dynCtx? side cut = some s := by
  unfold secondStrengthCombined
  rw [hm]

end AgreementWithMain

section CombinedPartition

private theorem stageAfterTwo (d : Decomposition ℚ) (k : Nat) (h : 3 ≤ k)
    (hb : k ≤ d.steps.length) (ho : k - 2 = d.origin) : phaseAt d k = some .transition := by
  have f : (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start ∧ z.start + 3 ≤ k)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _
    simp
    omega
  have h0 : ¬ k < d.origin := by omega
  have h1 : ¬ d.steps.length < k := by omega
  have fr : d.recent d.origin k = none := by
    unfold Decomposition.recent
    rw [f]
    rfl
  simp [phaseAt, fr, h0, h1]

/-- 来源独审补证 `Compatibility2597.lean`（`combinedOnFirst`）。
在 `ℚ` 上对研究稿参数族的每一个配置 `cfg`，只要 `firstPoint d j side (k - 2) = true`，
组合入口 `secondStrengthCombined cfg` 与主干现行 `Chan.Defs.Signal.secondStrength?` 的整个 `Option` 结果相等，
连主干返回 `none` 的情形也保持一致。本定理不能直接推广到独审补出的新锚族。 -/
theorem combinedOnFirst (cfg : SecondConfig) (d : Decomposition ℚ) (j : StrengthJudge ℚ)
    (c : RetestConsolJudge ℚ) (s : Option (SubFirstCtx ℚ)) (x : Option DynamicsCtx)
    (side : Dir) (k : Nat) (fp : firstPoint d j side (k - 2) = true) :
    secondStrengthCombined cfg d j c s x side k = secondStrength? d j side k := by
  cases hm : secondStrength? d j side k with
  | some value => exact secondStrengthCombined_eq_main_of_some cfg d j c s x side k value hm
  | none =>
    simp only [secondStrengthCombined, hm]
    unfold secondStrengthWith
    split
    · rfl
    · rename_i guard
      have hk : 3 ≤ k := by
        by_contra hh
        have hl : k < 3 := by omega
        simp [hl] at guard
      have ho : k - 2 = d.origin := by
        have g := fp
        simp only [firstPoint, Bool.and_eq_true, decide_eq_true_eq] at g
        exact g.1.1
      cases h1 : d.steps[k - 2]? with
      | none => rfl
      | some a =>
        cases h2 : d.steps[k - 1]? with
        | none => rfl
        | some b =>
          have hb : k ≤ d.steps.length := by
            by_contra hh
            have bad : d.steps.length ≤ k - 1 := by omega
            simp [List.getElem?_eq_none bad] at h2
          have ph := stageAfterTwo d k hk hb ho
          cases p1 : d.prices? (k - 3) with
          | none => rfl
          | some v =>
            cases p2 : d.prices? (k - 1) with
            | none => rfl
            | some w =>
              have hr := firstPoint_implies_recent_some d j side (k - 2) fp
              cases hz : d.recent 0 (k - 2) with
              | none => simp [hz] at hr
              | some z =>
                by_cases dirs : (a.dir != side || b.dir != side.flip) = true
                · simp [dirs]
                · have hn : ¬ k < 3 := by omega
                  exfalso
                  have hh : a.dir = side ∧ b.dir = side.flip := by simpa using dirs
                  simp [secondStrength?, hn, fp, ph, h1, h2, p1, p2, hz, hh.1, hh.2] at hm
                  repeat' split at hm
                  all_goals contradiction

/-- 来源独审补证 `Compatibility2597.lean`（`combinedPartition`）。
在 `ℚ` 上对研究稿参数族的每一个配置 `cfg`，先试主干 `secondStrength?` 为空再试 `secondStrengthWith cfg`
的结果，等于先按 `firstPoint d j side (k - 2)` 分域：一类为真走主干入口，一类为假才走所选配置。
本定理不能直接推广到独审补出的新锚族。 -/
theorem combinedPartition (cfg : SecondConfig) (d : Decomposition ℚ) (j : StrengthJudge ℚ)
    (c : RetestConsolJudge ℚ) (s : Option (SubFirstCtx ℚ)) (x : Option DynamicsCtx)
    (side : Dir) (k : Nat) :
    secondStrengthCombined cfg d j c s x side k =
      (if firstPoint d j side (k - 2) then secondStrength? d j side k
       else secondStrengthWith cfg d j c s x side k) := by
  cases fp : firstPoint d j side (k - 2) with
  | true => simpa using combinedOnFirst cfg d j c s x side k fp
  | false => simp [secondStrengthCombined, main_none_of_not_firstPoint d j side k fp]

end CombinedPartition

section RetestGateBounds

variable {P : Type u} [LinearOrder P]

/-- 来源独审补证 `Gates2597.lean`（`c4aRejectsBreak`）。
在任意宇宙线序价格上，不依赖具体盘背配方、回拉锚和账本：只要 `d.prices? (k - 3)` 与
`d.prices? (k - 1)` 可读，且回试末价 `b.2` 严格突破锚端末价 `a.2`（`ahead side.flip b.2 a.2 = true`），
则 `cfgC4a` 必返回 `none`。 -/
theorem c4aRejectsBreak (d : Decomposition P)
    (j : StrengthJudge P) (c : RetestConsolJudge P) (s : Option (SubFirstCtx P))
    (side : Dir) (k : Nat) (a b : P × P)
    (ha : d.prices? (k - 3) = some a) (hb : d.prices? (k - 1) = some b)
    (crossed : ahead side.flip b.2 a.2 = true) :
    secondStrengthCore cfgC4a d j c s side k = none := by
  cases a; cases b
  cases h₁ : d.steps[k - 2]? <;> cases h₂ : d.steps[k - 1]? <;>
    simp [cfgC4a, secondStrengthCore, ha, hb, h₁, h₂, evalRetest, crossed]

/-- 来源独审补证 `Gates2597.lean`（`c5aFiltersC6`）。
在任意宇宙线序价格上，当 `d.prices? (k - 3)` 与 `d.prices? (k - 1)` 可读时，
`cfgC5a` 等于以回试析取（不破锚端末价或盘背回调为真）过滤 `cfgC6`（包括其他公共门失败时两边同为空的情形）。 -/
theorem c5aFiltersC6 (d : Decomposition P)
    (j : StrengthJudge P) (c : RetestConsolJudge P) (s : Option (SubFirstCtx P))
    (side : Dir) (k : Nat) (a b : P × P)
    (ha : d.prices? (k - 3) = some a) (hb : d.prices? (k - 1) = some b) :
    secondStrengthCore cfgC5a d j c s side k =
       (if (!ahead side.flip b.2 a.2 || c d side (k - 3) (k - 1))
        then secondStrengthCore cfgC6 d j c s side k else none) := by
  cases a with
  | mk a₁ a₂ =>
    cases b with
    | mk b₁ b₂ =>
      cases he : ahead side.flip b₂ a₂ <;> cases hc : c d side (k - 3) (k - 1) <;>
        cases h₁ : d.steps[k - 2]? <;> cases h₂ : d.steps[k - 1]? <;>
        simp [cfgC5a, cfgC6, secondStrengthCore, ha, hb, h₁, h₂, evalRetest, he, hc]

end RetestGateBounds

section DisjointnessAndDepthZero

variable {P : Type u} [LinearOrder P]

/-- 来源研究稿 `Research2597/Structure.lean`（`secondPointCore_requireTransition_phase`）。
带 `PhasePolicy.requireTransition` 的纯序核候选在切点 `cut` 返回 `true`，蕴含 `phaseAt d cut = some .transition`。 -/
theorem secondPointCore_requireTransition_phase (cfg : CoreSecondConfig)
    (hph : cfg.phase = .requireTransition)
    (d : Decomposition P) (judge : StrengthJudge P) (consol : RetestConsolJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side : Dir) (cut : Nat)
    (h : secondPointCore cfg d judge consol subCtx? side cut = true) :
    phaseAt d cut = some .transition := by
  unfold secondPointCore secondStrengthCore at h
  rw [hph] at h
  unfold evalPhase at h
  by_cases hcond : (decide (cut < 3) || !evalCoreAnchor cfg.anchor d judge subCtx? side cut ||
      !(phaseAt d cut == some .transition)) = true
  · simp [hcond] at h
  · simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, not_or] at hcond
    by_contra hne
    exact hcond.2 hne

/-- 来源研究稿 `Research2597/Structure.lean`（`secondPointWith_requireTransition_phase`）。
带 `PhasePolicy.requireTransition` 的完整族候选在切点 `cut` 返回 `true`，蕴含 `phaseAt d cut = some .transition`。 -/
theorem secondPointWith_requireTransition_phase (cfg : SecondConfig)
    (hph : cfg.phase = .requireTransition)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (h : secondPointWith cfg d judge consol subCtx? dynCtx? side cut = true) :
    phaseAt d cut = some .transition := by
  unfold secondPointWith secondStrengthWith at h
  rw [hph] at h
  unfold evalPhase at h
  by_cases hcond : (decide (cut < 3) || !evalFullAnchor cfg.anchor d judge subCtx? dynCtx? side cut ||
      !(phaseAt d cut == some .transition)) = true
  · simp [hcond] at h
  · simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, not_or] at hcond
    by_contra hne
    exact hcond.2 hne

/-- 来源研究稿 `Research2597/Structure.lean`（`secondPointCore_requireTransition_disjoint_thirdPoint`）。
固定同一分解 `d` 与同一切点 `cut`，带 `PhasePolicy.requireTransition` 的纯序核候选为真时，
任意方向的 `Chan.Defs.Signal.thirdPoint d s' cut` 为 `false`。此为阶段门推论，不涉及跨观察起点或跨账重合。 -/
theorem secondPointCore_requireTransition_disjoint_thirdPoint (cfg : CoreSecondConfig)
    (hph : cfg.phase = .requireTransition)
    (d : Decomposition P) (judge : StrengthJudge P) (consol : RetestConsolJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side s' : Dir) (cut : Nat)
    (h : secondPointCore cfg d judge consol subCtx? side cut = true) :
    thirdPoint d s' cut = false := by
  have hp := secondPointCore_requireTransition_phase cfg hph d judge consol subCtx? side cut h
  unfold thirdPoint
  simp [hp]

/-- 来源研究稿 `Research2597/Structure.lean`（`secondPointCore_requireTransition_disjoint_oscillationPoint`）。
固定同一分解 `d` 与同一切点 `cut`，带 `PhasePolicy.requireTransition` 的纯序核候选为真时，
任意方向的 `Chan.Defs.Signal.oscillationPoint d s' cut` 为 `false`。此为阶段门推论，不涉及跨观察起点或宽称。 -/
theorem secondPointCore_requireTransition_disjoint_oscillationPoint (cfg : CoreSecondConfig)
    (hph : cfg.phase = .requireTransition)
    (d : Decomposition P) (judge : StrengthJudge P) (consol : RetestConsolJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side s' : Dir) (cut : Nat)
    (h : secondPointCore cfg d judge consol subCtx? side cut = true) :
    oscillationPoint d s' cut = false := by
  have hp := secondPointCore_requireTransition_phase cfg hph d judge consol subCtx? side cut h
  unfold oscillationPoint
  simp [hp]

/-- 来源研究稿 `Research2597/Structure.lean`（`secondPointWith_requireTransition_disjoint_third_and_osc`）。
固定同一分解 `d` 与同一切点 `cut`，带 `PhasePolicy.requireTransition` 的完整族候选为真时，
任意方向的 `thirdPoint` 与 `oscillationPoint` 均为 `false`。此为阶段门推论。 -/
theorem secondPointWith_requireTransition_disjoint_third_and_osc (cfg : SecondConfig)
    (hph : cfg.phase = .requireTransition)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side s' : Dir) (cut : Nat)
    (h : secondPointWith cfg d judge consol subCtx? dynCtx? side cut = true) :
    thirdPoint d s' cut = false ∧ oscillationPoint d s' cut = false := by
  have hp := secondPointWith_requireTransition_phase cfg hph d judge consol subCtx? dynCtx? side cut h
  exact ⟨by unfold thirdPoint; simp [hp], by unfold oscillationPoint; simp [hp]⟩

/-- 来源研究稿 `Research2597/Structure.lean`（`c2_depth0_none`）。
在 `ℚ` 上当 `d.depth = 0` 时，因不存在严格更小的自然数深度，`cfgC2a`、`cfgC2aPos` 与 `cfgC2b` 均返回 `none`。
本定理仅刻画此接口的深度条件，不推论原文分笔不存在二类点。 -/
theorem c2_depth0_none (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (dynCtx? : Option DynamicsCtx) (side : Dir) (cut : Nat) (hd0 : d.depth = 0) :
    secondStrengthCore cfgC2a d judge consol subCtx? side cut = none ∧
    secondStrengthCore cfgC2aPos d judge consol subCtx? side cut = none ∧
    secondStrengthWith cfgC2b d judge consol subCtx? dynCtx? side cut = none := by
  have hSubFalse : evalCoreAnchor .subLevelFirst d judge subCtx? side cut = false := by
    unfold evalCoreAnchor
    cases subCtx? with
    | none => rfl
    | some ctx =>
      unfold subFirstAnchor
      by_cases hlt : cut < 3
      · simp [hlt]
      · simp [hlt, hd0]
  have hDynFalse : evalFullAnchor .subLevelDivOnline d judge subCtx? dynCtx? side cut = false := by
    unfold evalFullAnchor
    by_cases hlt : cut < 3
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      cases dynCtx? <;> cases d.steps[cut - 3]? <;> simp [hd0]
  refine ⟨?_, ?_, ?_⟩
  · unfold secondStrengthCore cfgC2a; simp [hSubFalse]
  · unfold secondStrengthCore cfgC2aPos; simp [hSubFalse]
  · unfold secondStrengthWith cfgC2b; simp [hDynFalse]

end DisjointnessAndDepthZero

end Chan.Proofs.SecondPointCandidatesAgreement
