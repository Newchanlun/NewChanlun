import Research2597.Defs

/-!
# #2597 研究：候选二类买卖点入口的一般性结构性质

本文件证明票 #2597 要求的五组一般性结构定理（零 `sorry`、零 `native_decide`、零自定义公理）：
1. 买卖镜像等变（`OrderDual` 对偶，`secondStrengthCore_mirror`、`secondStrength_main_mirror`、`secondStrengthWith_mirror_of_anchor`）；
2. 在线性与前缀因果性（`secondStrengthWith_core_causal`、`c2b_prefix_causal` 及事后谓词 `c1a_empty_tail_at_turn_none`、`c1a_c1b_no_post_turn_block_none`）；
3. 与主干 `Chan.Defs.Signal.secondStrength?` 在 `firstPoint = true` 时的一致域定理（`c6_eq_main_of_firstPoint`、`c5a_eq_main_of_firstPoint_and_retest`、`c3_eq_main_of_firstPoint_and_retest`、`c4a_eq_main_of_firstPoint_and_pullback`、`c2aPos_eq_main_of_firstPoint_and_subFirst`、`secondStrengthCombined_eq_main_of_some`）；
4. 与 `thirdPoint`、`oscillationPoint` 的同分解互斥定理（凡带 `requireTransition` 必互斥），以及 `d.depth = 0` 下次级锚（`C2a`、`C2aPos`、`C2b`）恒为 `none`；
5. #2555 四条恒假规则（`sameLevelRule 0` 深度 1、`sameLevelSearchLeadRule 0/1` 深度 1、`noCapRule` 任意深度）上的 `C0`/`C3`/`C1a`/`C1b`（及同规则 `C2a`）恒假定理。
-/

namespace Research2597

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.DirectionReadersDefs
open Chan.Proofs.DirectionReadersStructure Chan.Proofs.DirectionReadersReachability

universe u

/-! ### 1. 镜像等变（OrderDual 对偶） -/

section MirrorEquivariance

variable {P : Type u} [LinearOrder P]

private theorem ahead_dual (side : Dir) (x y : P) :
    ahead side.flip (OrderDual.toDual x) (OrderDual.toDual y) = ahead side x y := by
  cases side <;> simp [ahead, Dir.flip, OrderDual.toDual_lt_toDual]

private theorem edge_dual (side : Dir) (b : Bar P) :
    edge side.flip (dualBar b) = OrderDual.toDual (edge side b) := by
  cases side <;> rfl

private theorem dualCenter_extendsWith (z : Center P) (s : Seg P) :
    z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by
  unfold Center.extendsWith
  rw [dual_core]
  exact dualBar_overlaps z.core s.range

private theorem decide_eq_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

private theorem dualDecomp_prices? {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (i : Nat) :
    d'.prices? i = (d.prices? i).map (fun p => (OrderDual.toDual p.1, OrderDual.toDual p.2)) := by
  unfold Decomposition.prices?
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  by_cases hi : i < d.steps.length
  · have hi' : i < d'.steps.length := by omega
    simp only [hi, hi', ↓reduceDIte, Option.map_some]
    have hbd := (d.ledger.price ⟨i, hi⟩).bound
    have hbd' := (d'.ledger.price ⟨i, hi'⟩).bound
    have hget : d'.steps[i]'hi' = dualSeg (d.steps[i]'hi) := by
      simp [h.stepsEq]
    rw [hbd.1, hbd.2, hbd'.1, hbd'.2, hget]
    rfl
  · have hi' : ¬ i < d'.steps.length := by omega
    simp [hi, hi']

private theorem dualDecomp_recent {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (since cut : Nat) :
    d'.recent since cut = (d.recent since cut).map Center.dual := by
  unfold Decomposition.recent
  rw [h.centersEq, List.filter_map]
  have hcomp : (fun z : Center (OrderDual P) => decide (since ≤ z.start ∧ z.start + 3 ≤ cut)) ∘ Center.dual =
      (fun z : Center P => decide (since ≤ z.start ∧ z.start + 3 ≤ cut)) := by
    funext z; rfl
  rw [hcomp, List.getLast?_map]

private theorem dualDecomp_phaseAt {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    phaseAt d' cut = phaseAt d cut := by
  unfold phaseAt
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  rw [h.originEq, hlen, dualDecomp_recent h]
  split
  · rfl
  · cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      simp only [Option.map_some, dual_stop]
      split
      · rfl
      · rw [h.stepsEq, List.getElem?_map]
        cases d.steps[cut - 1]? with
        | none => rfl
        | some s =>
          simp only [Option.map_some]
          by_cases he : z.extendsWith s
          · have he' : z.dual.extendsWith (dualSeg s) := (dualCenter_extendsWith z s).mpr he
            simp [he, he']
          · have he' : ¬ z.dual.extendsWith (dualSeg s) := fun hc => he ((dualCenter_extendsWith z s).mp hc)
            simp [he, he']

private theorem dualCenter_zZone_hull (z : Center P) :
    z.dual.zZone.hull = dualBar z.zZone.hull := by
  rw [zZone_dual]
  rfl

private theorem gapUp_dualBar (a b : Bar P) :
    gapUp (dualBar a) (dualBar b) ↔ gapDown a b := by
  simp [gapUp, gapDown, dualBar, OrderDual.toDual_lt_toDual]

private theorem gapDown_dualBar (a b : Bar P) :
    gapDown (dualBar a) (dualBar b) ↔ gapUp a b := by
  simp [gapUp, gapDown, dualBar, OrderDual.toDual_lt_toDual]

private theorem classifyTrend_dual {xs : List (Seg P)} {xs' : List (Seg (OrderDual P))}
    (b : Finished xs) (b' : Finished xs')
    (hcs : b'.centers = b.centers.map Center.dual) :
    classifyTrend b' = (classifyTrend b).map TrendKind.dual := by
  unfold classifyTrend
  rw [hcs]
  cases hbc : b.centers with
  | nil => rfl
  | cons c1 rest =>
    cases rest with
    | nil => rfl
    | cons c2 rest2 =>
      let pairs := (c1 :: c2 :: rest2).zip (c2 :: rest2)
      let pairs' := (c1.dual :: c2.dual :: rest2.map Center.dual).zip (c2.dual :: rest2.map Center.dual)
      have hzip : pairs' = pairs.map (fun p => (p.1.dual, p.2.dual)) := by
        show (List.map Center.dual (c1 :: c2 :: rest2)).zip (List.map Center.dual (c2 :: rest2)) = _
        exact List.zip_map
      have hallUp : pairs'.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) =
          pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) := by
        rw [hzip, List.all_map]
        congr 1; funext p
        simp only [Function.comp_apply, dualCenter_zZone_hull]
        exact decide_eq_of_iff (gapUp_dualBar p.1.zZone.hull p.2.zZone.hull)
      have hallDn : pairs'.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) =
          pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) := by
        rw [hzip, List.all_map]
        congr 1; funext p
        simp only [Function.comp_apply, dualCenter_zZone_hull]
        exact decide_eq_of_iff (gapDown_dualBar p.1.zZone.hull p.2.zZone.hull)
      change (if pairs'.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) then some .uptrend
        else if pairs'.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) then some .downtrend
        else none) =
        Option.map TrendKind.dual
          (if pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) then some .uptrend
           else if pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) then some .downtrend
           else none)
      rw [hallUp, hallDn]
      by_cases hu : pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) = true
      · have hnotd : pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = false := by
          have hmem := List.all_eq_true.mp hu (c1, c2) (by simp [pairs])
          simp only [decide_eq_true_eq] at hmem
          have hnd : ¬ gapDown c1.zZone.hull c2.zZone.hull := by
            unfold gapUp at hmem; unfold gapDown
            have h1 := c1.zZone.hull.ordered; have h2 := c2.zZone.hull.ordered
            exact not_lt_of_ge (le_trans (le_trans h1 (le_of_lt hmem)) h2)
          rw [List.all_eq_false]
          exact ⟨(c1, c2), by simp [pairs], by simp [hnd]⟩
        rw [hu, hnotd]; rfl
      · simp only [Bool.not_eq_true] at hu
        by_cases hd : pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = true
        · rw [hu, hd]; rfl
        · simp only [Bool.not_eq_true] at hd
          rw [hu, hd]; rfl

private theorem any_eq_of_map_eq {α β γ : Type _} (xs : List α) (ys : List β)
    (f : α → γ) (g : β → γ) (p : α → Bool) (q : β → Bool)
    (hm : xs.map f = ys.map g) (hpq : ∀ a b, f a = g b → p a = q b) :
    xs.any p = ys.any q := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hm
  | cons a as ih =>
    cases ys with
    | nil => simp at hm
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hm
      simp only [List.any_cons]
      rw [hpq a b hm.1, ih bs hm.2]

private theorem firstExit_dual (z : Center P) (dep : Dir) (x : P) :
    firstExit z.dual dep.flip (OrderDual.toDual x) = firstExit z dep x := by
  unfold firstExit
  rw [dual_core, edge_dual, ahead_dual]

/-- 主干 `firstPoint` 在 `IsDualDecomp` 下严格镜像等变。 -/
theorem firstPoint_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k) (side : Dir) (cut : Nat) :
    firstPoint d' jD side.flip cut = firstPoint d jP side cut := by
  rw [← firstPointWith_main_eq, ← firstPointWith_main_eq]
  exact firstPointWith_mirror readClose_mirror readOpen_mirror h hj side cut

/-- C3 锚（`completedTurnNoDiv`）在 `IsDualDecomp` 下严格镜像等变。 -/
theorem completedTurnNoDiv_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (side : Dir) (cut : Nat) :
    completedTurnNoDiv d' side.flip cut = completedTurnNoDiv d side cut := by
  unfold completedTurnNoDiv
  cases side with
  | up =>
    dsimp only [Dir.flip]
    rw [h.originEq, dualDecomp_phaseAt h]
    congr 1
    apply any_eq_of_map_eq d'.ledger.completed d.ledger.completed
      (fun b => (b.first, b.stop, b.centers))
      (fun b => (b.first, b.stop, b.centers.map Center.dual))
      _ _ h.completedEq
    intro b' b hbe
    simp only [Prod.mk.injEq] at hbe
    obtain ⟨_, hstop, hcs⟩ := hbe
    have htr : (classifyTrend b' = some .uptrend) ↔ (classifyTrend b = some .downtrend) := by
      rw [classifyTrend_dual b b' hcs]
      cases classifyTrend b with
      | none => simp
      | some tk => cases tk <;> simp [TrendKind.dual]
    have h1 : decide (b'.stop = cut ∧ classifyTrend b' = some .uptrend) =
        decide (b.stop = cut ∧ classifyTrend b = some .downtrend) := by
      rw [hstop]; exact decide_eq_of_iff (and_congr Iff.rfl htr)
    rw [h1]
    congr 1
    rw [hcs, ← List.map_reverse, h.closingEq (cut - 1), dualDecomp_prices? h (cut - 1)]
    cases b.centers.reverse with
    | nil => rfl
    | cons z rest =>
      cases rest with
      | nil => rfl
      | cons prev _ =>
        cases d.closingDir? (cut - 1) with
        | none => rfl
        | some closing =>
          cases d.prices? (cut - 1) with
          | none => rfl
          | some pr =>
            rcases pr with ⟨_, lastPrice⟩
            simp only [List.map_cons, Option.map_some, dual_stop]
            have hfe : firstExit z.dual .up (OrderDual.toDual lastPrice) = firstExit z .down lastPrice :=
              firstExit_dual z .down lastPrice
            rw [hfe]
            congr 1
            have hcl : (closing.flip = .up) ↔ (closing = .down) := by cases closing <;> simp [Dir.flip]
            exact decide_eq_of_iff (and_congr Iff.rfl (and_congr Iff.rfl hcl))
  | down =>
    dsimp only [Dir.flip]
    rw [h.originEq, dualDecomp_phaseAt h]
    congr 1
    apply any_eq_of_map_eq d'.ledger.completed d.ledger.completed
      (fun b => (b.first, b.stop, b.centers))
      (fun b => (b.first, b.stop, b.centers.map Center.dual))
      _ _ h.completedEq
    intro b' b hbe
    simp only [Prod.mk.injEq] at hbe
    obtain ⟨_, hstop, hcs⟩ := hbe
    have htr : (classifyTrend b' = some .downtrend) ↔ (classifyTrend b = some .uptrend) := by
      rw [classifyTrend_dual b b' hcs]
      cases classifyTrend b with
      | none => simp
      | some tk => cases tk <;> simp [TrendKind.dual]
    have h1 : decide (b'.stop = cut ∧ classifyTrend b' = some .downtrend) =
        decide (b.stop = cut ∧ classifyTrend b = some .uptrend) := by
      rw [hstop]; exact decide_eq_of_iff (and_congr Iff.rfl htr)
    rw [h1]
    congr 1
    rw [hcs, ← List.map_reverse, h.closingEq (cut - 1), dualDecomp_prices? h (cut - 1)]
    cases b.centers.reverse with
    | nil => rfl
    | cons z rest =>
      cases rest with
      | nil => rfl
      | cons prev _ =>
        cases d.closingDir? (cut - 1) with
        | none => rfl
        | some closing =>
          cases d.prices? (cut - 1) with
          | none => rfl
          | some pr =>
            rcases pr with ⟨_, lastPrice⟩
            simp only [List.map_cons, Option.map_some, dual_stop]
            have hfe : firstExit z.dual .down (OrderDual.toDual lastPrice) = firstExit z .up lastPrice :=
              firstExit_dual z .up lastPrice
            rw [hfe]
            congr 1
            have hcl : (closing.flip = .down) ↔ (closing = .up) := by cases closing <;> simp [Dir.flip]
            exact decide_eq_of_iff (and_congr Iff.rfl (and_congr Iff.rfl hcl))

/-- C2a 锚（`subFirstAnchor`）在双层 `IsDualDecomp` 下严格镜像等变。 -/
theorem subFirstAnchor_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') {ctx : SubFirstCtx P} {ctx' : SubFirstCtx (OrderDual P)}
    (hSub : IsDualDecomp ctx.dSub ctx'.dSub) (hCut : ctx'.subCut = ctx.subCut)
    (hj : ∀ z i k, ctx'.subJudge ctx'.dSub z.dual i k = ctx.subJudge ctx.dSub z i k)
    (side : Dir) (cut : Nat) :
    subFirstAnchor d' ctx' side.flip cut = subFirstAnchor d ctx side cut := by
  unfold subFirstAnchor
  by_cases hlt : cut < 3
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, h.depthEq, hSub.depthEq, hCut]
    rw [firstPoint_mirror hSub hj side ctx.subCut]
    have hsrc : ctx'.dSub.steps[ctx.subCut - 1]?.map (fun s => s.source.last) =
        ctx.dSub.steps[ctx.subCut - 1]?.map (fun s => s.source.last) := by
      rw [hSub.stepsEq, List.getElem?_map]
      cases ctx.dSub.steps[ctx.subCut - 1]? <;> rfl
    have hsrc2 : d'.steps[cut - 3]?.map (fun s => s.source.last) =
        d.steps[cut - 3]?.map (fun s => s.source.last) := by
      rw [h.stepsEq, List.getElem?_map]
      cases d.steps[cut - 3]? <;> rfl
    rw [hsrc, hsrc2]

/-- C4 锚（`morphPullbackAnchor`）在 `IsDualDecomp` 下严格镜像等变。 -/
theorem morphPullbackAnchor_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (side : Dir) (cut : Nat) :
    morphPullbackAnchor d' side.flip cut = morphPullbackAnchor d side cut := by
  unfold morphPullbackAnchor
  by_cases hlt : cut < 3
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, dualDecomp_recent h, dualDecomp_prices? h]
    cases d.recent 0 (cut - 2) with
    | none => rfl
    | some z =>
      cases d.prices? (cut - 3) with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨_, firstPrice⟩
        cases d.prices? (cut - 2) with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨_, reboundExit⟩
          simp only [Option.map_some]
          rw [firstExit_dual z side.flip firstPrice, dual_core, edge_dual, ahead_dual]

/-- C5/C6 锚（`localTurnAnchor`）在 `IsDualDecomp` 下严格镜像等变。 -/
theorem localTurnAnchor_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (side : Dir) (cut : Nat) :
    localTurnAnchor d' side.flip cut = localTurnAnchor d side cut := by
  unfold localTurnAnchor
  by_cases hlt : cut < 3
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, h.closingEq (cut - 3)]
    cases d.closingDir? (cut - 3) with
    | none => rfl
    | some c =>
      cases c <;> cases side <;> rfl

/-- 纯序核全族镜像等变定理：覆盖 `C0`、`C2a`、`C2aPos`、`C3`、`C4a`、`C4b`、`C5a`、`C5b`、`C6`。 -/
theorem secondStrengthCore_mirror (cfg : CoreSecondConfig)
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k)
    {cP : RetestConsolJudge P} {cD : RetestConsolJudge (OrderDual P)}
    (hc : ∀ s i k, cD d' s.flip i k = cP d s i k)
    {subP : Option (SubFirstCtx P)} {subD : Option (SubFirstCtx (OrderDual P))}
    (hsub : match subP, subD with
      | none, none => True
      | some a, some b => IsDualDecomp a.dSub b.dSub ∧ b.subCut = a.subCut ∧
          (∀ z i k, b.subJudge b.dSub z.dual i k = a.subJudge a.dSub z i k)
      | _, _ => False)
    (side : Dir) (cut : Nat) :
    secondStrengthCore cfg d' jD cD subD side.flip cut =
    secondStrengthCore cfg d jP cP subP side cut := by
  have hAnchor : evalCoreAnchor cfg.anchor d' jD subD side.flip cut =
      evalCoreAnchor cfg.anchor d jP subP side cut := by
    cases cfg.anchor with
    | sameLevelFirst => exact firstPoint_mirror h hj side (cut - 2)
    | subLevelFirst =>
      unfold evalCoreAnchor
      cases subP with
      | none =>
        cases subD with
        | none => rfl
        | some _ => exact False.elim hsub
      | some a =>
        cases subD with
        | none => exact False.elim hsub
        | some b => exact subFirstAnchor_mirror h hsub.1 hsub.2.1 hsub.2.2 side cut
    | completedTurnNoDiv => exact completedTurnNoDiv_mirror h side (cut - 2)
    | morphPullbackCenter => exact morphPullbackAnchor_mirror h side cut
    | localTurnExtreme => exact localTurnAnchor_mirror h side cut
  have hPhase : evalPhase cfg.phase d' cut = evalPhase cfg.phase d cut := by
    cases cfg.phase with
    | requireTransition => simp [evalPhase, dualDecomp_phaseAt h]
    | anyPhase => rfl
  unfold secondStrengthCore
  rw [hAnchor, hPhase]
  split
  · rfl
  · rw [h.stepsEq, List.getElem?_map, List.getElem?_map, dualDecomp_prices? h, dualDecomp_prices? h]
    cases d.steps[cut - 2]? with
    | none => rfl
    | some rebound =>
      cases d.steps[cut - 1]? with
      | none => rfl
      | some test =>
        cases d.prices? (cut - 3) with
        | none => rfl
        | some p1 =>
          rcases p1 with ⟨_, firstPrice⟩
          cases d.prices? (cut - 1) with
          | none => rfl
          | some p2 =>
            rcases p2 with ⟨_, secondPrice⟩
            simp only [Option.map_some]
            have hdir1 : ((dualSeg rebound).dir != side.flip) = (rebound.dir != side) := by
              simp only [dualSeg]; cases rebound.dir <;> cases side <;> rfl
            have hdir2 : ((dualSeg test).dir != side.flip.flip) = (test.dir != side.flip) := by
              simp only [dualSeg]; cases test.dir <;> cases side <;> rfl
            rw [hdir1, hdir2]
            by_cases hdir : (rebound.dir != side || test.dir != side.flip) = true
            · simp [hdir]
            · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
              have hRet : evalRetest cfg.retest d' cD side.flip cut (OrderDual.toDual firstPrice) (OrderDual.toDual secondPrice) =
                  evalRetest cfg.retest d cP side cut firstPrice secondPrice := by
                cases cfg.retest with
                | positionOnly => rfl
                | noNewExtreme =>
                  simp only [evalRetest, ahead_dual]
                | noNewExtremeOrConsolDiv =>
                  simp only [evalRetest, ahead_dual, hc]
              rw [hRet]
              by_cases hret : (!evalRetest cfg.retest d cP side cut firstPrice secondPrice) = true
              · simp [hret]
              · simp only [hret, Bool.false_eq_true, ↓reduceIte]
                unfold classifySecondStrength
                rw [dualDecomp_recent h]
                cases d.recent 0 (cut - 2) with
                | none =>
                  cases cfg.center with
                  | requirePriorCenter => rfl
                  | optionalPriorCenter => simp only [ahead_dual]; rfl
                | some z =>
                  simp only [Option.map_some]
                  have h1 : ahead side.flip (edge side.flip.flip (dualSeg test).range) (edge side.flip z.dual.core) =
                      ahead side (edge side.flip test.range) (edge side z.core) := by
                    change ahead side.flip (edge side.flip.flip (dualBar test.range)) (edge side.flip z.dual.core) = _
                    rw [dual_core, edge_dual, edge_dual, ahead_dual]
                  rw [h1, ahead_dual]

/-- 主干 `Chan.Defs.Signal.secondStrength?` 在 `IsDualDecomp` 下严格镜像等变。 -/
theorem secondStrength_main_mirror {P : Type} [LinearOrder P]
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k)
    (side : Dir) (cut : Nat) :
    secondStrength? d' jD side.flip cut = secondStrength? d jP side cut := by
  rw [← c0_eq_main d' jD (fun _ _ _ _ => false) none, ← c0_eq_main d jP (fun _ _ _ _ => false) none]
  exact secondStrengthCore_mirror cfgC0 h hj (fun _ _ _ => rfl) trivial side cut

end MirrorEquivariance

/-- 含 `ℚ` 动力学锚（`C2b`、`C1a`、`C1b`）的条件镜像等变：若调用方提供的动力学锚在取负镜像输入上等变，
则整条 `secondStrengthWith` 保持镜像等变。 -/
theorem secondStrengthWith_mirror_of_anchor {cfg : SecondConfig}
    {d d' : Decomposition ℚ} {jP jD : StrengthJudge ℚ}
    {cP cD : RetestConsolJudge ℚ}
    {subP subD : Option (SubFirstCtx ℚ)} {dynP dynD : Option DynamicsCtx}
    {side : Dir} {cut : Nat}
    (hdirAt : ∀ (i : Nat), d'.steps[i]?.map (fun s : Seg ℚ => s.dir) =
      (d.steps[i]?.map (fun s : Seg ℚ => s.dir)).map Dir.flip)
    (hphase : phaseAt d' cut = phaseAt d cut)
    (hanchor : evalFullAnchor cfg.anchor d' jD subD dynD side.flip cut =
      evalFullAnchor cfg.anchor d jP subP dynP side cut)
    (hprices : ∀ i, d'.prices? i = (d.prices? i).map (fun p => (-p.1, -p.2)))
    (hrecent : (d'.recent 0 (cut - 2)).map (fun z : Center ℚ => (z.core.lo, z.core.hi)) =
      (d.recent 0 (cut - 2)).map (fun z : Center ℚ => (-z.core.hi, -z.core.lo)))
    (hrange : ∀ (i : Nat), d'.steps[i]?.map (fun s : Seg ℚ => (s.range.lo, s.range.hi)) =
      (d.steps[i]?.map (fun s : Seg ℚ => (-s.range.hi, -s.range.lo))))
    (hconsol : ∀ s i k, cD d' s.flip i k = cP d s i k) :
    secondStrengthWith cfg d' jD cD subD dynD side.flip cut =
    secondStrengthWith cfg d jP cP subP dynP side cut := by
  have hPh : evalPhase cfg.phase d' cut = evalPhase cfg.phase d cut := by
    cases cfg.phase with
    | requireTransition => simp [evalPhase, hphase]
    | anyPhase => rfl
  have haheadNeg : ∀ (s : Dir) (x y : ℚ), ahead s.flip (-x) (-y) = ahead s x y := by
    intro s x y
    cases s <;> simp [ahead, Dir.flip, neg_lt_neg_iff]
  unfold secondStrengthWith
  rw [hanchor, hPh]
  by_cases htop : (decide (cut < 3) || !evalFullAnchor cfg.anchor d jP subP dynP side cut ||
      !evalPhase cfg.phase d cut) = true
  · simp [htop]
  · simp only [htop, Bool.false_eq_true, ↓reduceIte]
    cases hrb : d.steps[cut - 2]? with
    | none =>
      have hrb' : d'.steps[cut - 2]? = none := by
        have hda := hdirAt (cut - 2); rw [hrb] at hda
        cases h' : d'.steps[cut - 2]? with
        | none => rfl
        | some _ => rw [h'] at hda; simp at hda
      simp [hrb']
    | some rebound =>
      have hrbEx : ∃ rebound', d'.steps[cut - 2]? = some rebound' ∧ rebound'.dir = rebound.dir.flip := by
        have hda := hdirAt (cut - 2); rw [hrb] at hda
        cases h' : d'.steps[cut - 2]? with
        | none => rw [h'] at hda; simp at hda
        | some r' => rw [h'] at hda; simp at hda; exact ⟨r', rfl, hda⟩
      rcases hrbEx with ⟨rebound', hrb', hrbDir⟩
      cases hts : d.steps[cut - 1]? with
      | none =>
        have hts' : d'.steps[cut - 1]? = none := by
          have hda := hdirAt (cut - 1); rw [hts] at hda
          cases h' : d'.steps[cut - 1]? with
          | none => rfl
          | some _ => rw [h'] at hda; simp at hda
        simp [hrb', hts']
      | some test =>
        have htsEx : ∃ test', d'.steps[cut - 1]? = some test' ∧ test'.dir = test.dir.flip ∧
            test'.range.lo = -test.range.hi ∧ test'.range.hi = -test.range.lo := by
          have hd := hdirAt (cut - 1); rw [hts] at hd
          have hr := hrange (cut - 1); rw [hts] at hr
          cases h' : d'.steps[cut - 1]? with
          | none => rw [h'] at hd; simp at hd
          | some t' =>
            rw [h'] at hd hr; simp at hd hr
            exact ⟨t', rfl, hd, hr.1, hr.2⟩
        rcases htsEx with ⟨test', hts', htsDir, htsLo, htsHi⟩
        rw [hrb', hts', hprices (cut - 3), hprices (cut - 1)]
        cases d.prices? (cut - 3) with
        | none => rfl
        | some p1 =>
          rcases p1 with ⟨_, firstPrice⟩
          cases d.prices? (cut - 1) with
          | none => rfl
          | some p2 =>
            rcases p2 with ⟨_, secondPrice⟩
            simp only [Option.map_some]
            have hd1 : (rebound'.dir != side.flip) = (rebound.dir != side) := by
              rw [hrbDir]; cases rebound.dir <;> cases side <;> rfl
            have hd2 : (test'.dir != side.flip.flip) = (test.dir != side.flip) := by
              rw [htsDir]; cases test.dir <;> cases side <;> rfl
            rw [hd1, hd2]
            by_cases hdir : (rebound.dir != side || test.dir != side.flip) = true
            · simp [hdir]
            · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
              have hRet : evalRetest cfg.retest d' cD side.flip cut (-firstPrice) (-secondPrice) =
                  evalRetest cfg.retest d cP side cut firstPrice secondPrice := by
                cases cfg.retest with
                | positionOnly => rfl
                | noNewExtreme => simp only [evalRetest, haheadNeg]
                | noNewExtremeOrConsolDiv => simp only [evalRetest, haheadNeg, hconsol]
              rw [hRet]
              by_cases hret : (!evalRetest cfg.retest d cP side cut firstPrice secondPrice) = true
              · simp [hret]
              · simp only [hret, Bool.false_eq_true, ↓reduceIte]
                unfold classifySecondStrength
                cases hz : d.recent 0 (cut - 2) with
                | none =>
                  have hz' : d'.recent 0 (cut - 2) = none := by
                    rw [hz] at hrecent
                    cases h' : d'.recent 0 (cut - 2) with
                    | none => rfl
                    | some _ => rw [h'] at hrecent; simp at hrecent
                  rw [hz']
                  cases cfg.center with
                  | requirePriorCenter => rfl
                  | optionalPriorCenter => simp only [haheadNeg]
                | some z =>
                  have hzEx : ∃ z', d'.recent 0 (cut - 2) = some z' ∧
                      z'.core.lo = -z.core.hi ∧ z'.core.hi = -z.core.lo := by
                    rw [hz] at hrecent
                    cases h' : d'.recent 0 (cut - 2) with
                    | none => rw [h'] at hrecent; simp at hrecent
                    | some z' => rw [h'] at hrecent; simp at hrecent; exact ⟨z', rfl, hrecent.1, hrecent.2⟩
                  rcases hzEx with ⟨z', hz', hzLo, hzHi⟩
                  rw [hz']
                  have hTop : ahead side.flip (edge side.flip.flip test'.range) (edge side.flip z'.core) =
                      ahead side (edge side.flip test.range) (edge side z.core) := by
                    cases side with
                    | up =>
                      change ahead .down test'.range.hi z'.core.lo = ahead .up test.range.lo z.core.hi
                      rw [htsHi, hzLo]; exact haheadNeg .up test.range.lo z.core.hi
                    | down =>
                      change ahead .up test'.range.lo z'.core.hi = ahead .down test.range.hi z.core.lo
                      rw [htsLo, hzHi]; exact haheadNeg .down test.range.hi z.core.lo
                  dsimp only
                  rw [hTop, haheadNeg]

/-! ### 2. 在线性与前缀因果性 -/

section OnlineCausality

/-- 真实回试盘整背驰判定器 `realConsolRetestJudge` 的前缀因果性：
只要两段历史截至回试段终点 `testSeg.source.last` 相同，结果相同。 -/
theorem realConsolRetestJudge_causal (recipe : ForceRecipe) (mode : ForceCompareMode)
    (d : Decomposition ℚ) (side : Dir) (prevIdx testIdx : Nat) (h₁ h₂ : List ℚ)
    (testSeg : Seg ℚ) (ht : d.steps[testIdx]? = some testSeg)
    (hpre : h₁.take (testSeg.source.last + 1) = h₂.take (testSeg.source.last + 1)) :
    realConsolRetestJudge recipe mode h₁ d side prevIdx testIdx =
    realConsolRetestJudge recipe mode h₂ d side prevIdx testIdx := by
  unfold realConsolRetestJudge
  rw [ht]
  cases d.steps[prevIdx]? with
  | none => rfl
  | some prevSeg =>
    by_cases hord : prevSeg.source.last ≤ testSeg.source.first
    · simp only [hord, ↓reduceDIte, hpre]
    · simp only [hord, ↓reduceDIte]

/-- 辅助：`divJudge` 在给定离开段下标 `j` 上的前缀因果性。 -/
theorem divJudge_prefix_causal (recipe : ForceRecipe) (mode : ForceCompareMode)
    (d : Decomposition ℚ) (z : Center ℚ) (i j : Nat) (h₁ h₂ : List ℚ)
    (cSeg : Seg ℚ) (hc : d.steps[j]? = some cSeg)
    (hpre : h₁.take (cSeg.source.last + 1) = h₂.take (cSeg.source.last + 1)) :
    divJudge recipe mode h₁ d z i j = divJudge recipe mode h₂ d z i j := by
  unfold divJudge
  rw [hc]
  simp only [Id.run, pure, hpre]

/-- 纯序核全族在线前缀因果性：固定分解 `d`、接入主干 `divJudge` 与 `realConsolRetestJudge` 时，
只要两段历史截至锚前段与回试段右端相同（`C2a` 另含次级锚一致），
对任意未来后缀 `tail₁`、`tail₂` 返回完全一致（覆盖 `C0`、`C2a`、`C2aPos`、`C3`、`C4a`、`C4b`、`C5a`、`C5b`、`C6`）。 -/
theorem secondStrengthWith_core_causal (cfg : CoreSecondConfig)
    (recipe cRecipe : ForceRecipe) (mode cMode : ForceCompareMode)
    (d : Decomposition ℚ) (subCtx1 subCtx2 : Option (SubFirstCtx ℚ))
    (dyn1 dyn2 : Option DynamicsCtx) (side : Dir) (cut : Nat)
    (h₁ h₂ : List ℚ) (prevSeg testSeg : Seg ℚ)
    (hprev : d.steps[cut - 3]? = some prevSeg)
    (htest : d.steps[cut - 1]? = some testSeg)
    (hprePrev : h₁.take (prevSeg.source.last + 1) = h₂.take (prevSeg.source.last + 1))
    (hpreTest : h₁.take (testSeg.source.last + 1) = h₂.take (testSeg.source.last + 1))
    (hsubEq : cfg.anchor = .subLevelFirst →
      evalCoreAnchor .subLevelFirst d (divJudge recipe mode h₁) subCtx1 side cut =
      evalCoreAnchor .subLevelFirst d (divJudge recipe mode h₂) subCtx2 side cut) :
    secondStrengthWith cfg.toFull d (divJudge recipe mode h₁)
      (realConsolRetestJudge cRecipe cMode h₁) subCtx1 dyn1 side cut =
    secondStrengthWith cfg.toFull d (divJudge recipe mode h₂)
      (realConsolRetestJudge cRecipe cMode h₂) subCtx2 dyn2 side cut := by
  rw [secondStrengthWith_core_eq, secondStrengthWith_core_eq]
  unfold secondStrengthCore
  have hAnchor : evalCoreAnchor cfg.anchor d (divJudge recipe mode h₁) subCtx1 side cut =
      evalCoreAnchor cfg.anchor d (divJudge recipe mode h₂) subCtx2 side cut := by
    cases ha : cfg.anchor with
    | sameLevelFirst =>
      unfold evalCoreAnchor firstPoint
      have hsub : cut - 2 - 1 = cut - 3 := by omega
      have hEq : ∀ z i, divJudge recipe mode h₁ d z i (cut - 2 - 1) =
          divJudge recipe mode h₂ d z i (cut - 2 - 1) := by
        intro z i; rw [hsub]; exact divJudge_prefix_causal recipe mode d z i (cut - 3) h₁ h₂ prevSeg hprev hprePrev
      simp only [hEq]
    | subLevelFirst => exact hsubEq ha
    | completedTurnNoDiv => rfl
    | morphPullbackCenter => rfl
    | localTurnExtreme => rfl
  rw [hAnchor]
  split
  · rfl
  · cases d.steps[cut - 2]? with
    | none => rfl
    | some rebound =>
      rw [htest]
      cases d.prices? (cut - 3) with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨_, firstPrice⟩
        cases d.prices? (cut - 1) with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨_, secondPrice⟩
          by_cases hdir : (rebound.dir != side || testSeg.dir != side.flip) = true
          · simp [hdir]
          · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
            have hRet : evalRetest cfg.retest d (realConsolRetestJudge cRecipe cMode h₁) side cut firstPrice secondPrice =
                evalRetest cfg.retest d (realConsolRetestJudge cRecipe cMode h₂) side cut firstPrice secondPrice := by
              cases cfg.retest with
              | positionOnly => rfl
              | noNewExtreme => rfl
              | noNewExtremeOrConsolDiv =>
                simp only [evalRetest]
                rw [realConsolRetestJudge_causal cRecipe cMode d side (cut - 3) (cut - 1) h₁ h₂ testSeg htest hpreTest]
            rw [hRet]

/-- C2b（`subLevelDivOnline`）在线前缀因果性：固定分析器、分解与小级规格，
只要截至锚前段与回试段右端的价格前缀相同，对任意未来后缀 `tail₁`、`tail₂` 返回完全一致。 -/
theorem c2b_prefix_causal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small subSince bigSince : Nat) (subSpec bigSpec : ForceSpec) (mode : ForceCompareMode)
    (cRecipe : ForceRecipe) (cMode : ForceCompareMode)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (side : Dir) (cut : Nat) (h₁ h₂ tail₁ tail₂ : List ℚ)
    (prevSeg testSeg : Seg ℚ)
    (hprev : d.steps[cut - 3]? = some prevSeg)
    (htest : d.steps[cut - 1]? = some testSeg)
    (hprePrev : h₁.take (prevSeg.source.last + 1) = h₂.take (prevSeg.source.last + 1))
    (hpreTest : h₁.take (testSeg.source.last + 1) = h₂.take (testSeg.source.last + 1)) :
    let ctx1 : DynamicsCtx := ⟨rule, analyse, small, subSince, bigSince, h₁, tail₁, subSpec, bigSpec, mode⟩
    let ctx2 : DynamicsCtx := ⟨rule, analyse, small, subSince, bigSince, h₂, tail₂, subSpec, bigSpec, mode⟩
    secondStrengthWith cfgC2b d judge (realConsolRetestJudge cRecipe cMode h₁) subCtx? (some ctx1) side cut =
    secondStrengthWith cfgC2b d judge (realConsolRetestJudge cRecipe cMode h₂) subCtx? (some ctx2) side cut := by
  dsimp only
  unfold secondStrengthWith cfgC2b evalFullAnchor
  have hAnc : (if cut < 3 then false
      else decide (small < d.depth) &&
        DivOnline rule analyse small subSince (h₁.take (prevSeg.source.last + 1)) side.flip subSpec mode) =
      (if cut < 3 then false
      else decide (small < d.depth) &&
        DivOnline rule analyse small subSince (h₂.take (prevSeg.source.last + 1)) side.flip subSpec mode) := by
    rw [hprePrev]
  simp only [hprev, hAnc]
  by_cases htop : (decide (cut < 3) ||
      !(if cut < 3 then false
        else decide (small < d.depth) &&
          DivOnline rule analyse small subSince (h₂.take (prevSeg.source.last + 1)) side.flip subSpec mode) ||
      !evalPhase .requireTransition d cut) = true
  · simp only [htop, ↓reduceIte]
  · simp only [htop, Bool.false_eq_true, ↓reduceIte]
    cases d.steps[cut - 2]? with
    | none => rfl
    | some rebound =>
      rw [htest]
      cases d.prices? (cut - 3) with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨_, firstPrice⟩
        cases d.prices? (cut - 1) with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨_, secondPrice⟩
          have hrc := realConsolRetestJudge_causal cRecipe cMode d side (cut - 3) (cut - 1) h₁ h₂ testSeg htest hpreTest
          simp only [evalRetest, hrc]
          rfl

/-- 辅助：若 `analyse big (hTurn ++ tailFromTurn)` 上无有效 `oldTrend?`，则 `SmallDivTriggersBigTurn = false`。 -/
theorem smallDivTriggersBigTurn_false_of_oldTrend_none (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small big since turn : Nat) (hTurn tailFromTurn : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hnoOld : ∀ g, analyse big (hTurn ++ tailFromTurn) = some g → oldTrend? g.stage side turn = none) :
    SmallDivTriggersBigTurn rule analyse small big since turn hTurn tailFromTurn side spec mode = false := by
  unfold SmallDivTriggersBigTurn
  cases hg : analyse big (hTurn ++ tailFromTurn) with
  | none => simp
  | some g =>
    cases analyse (big - 1) (hTurn ++ tailFromTurn) with
    | none => simp
    | some sub => simp [hnoOld g hg]

/-- 辅助：若 `analyse big (hTurn ++ tailFromTurn)` 上无有效 `oldTrend?`，则 `TurnWithoutSameLevelDiv = false`。 -/
theorem turnWithoutSameLevelDiv_false_of_oldTrend_none (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (big since : Nat) (hTurn tailFromTurn : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hnoOld : ∀ g, analyse big (hTurn ++ tailFromTurn) = some g → oldTrend? g.stage side (hTurn.length - 1) = none) :
    TurnWithoutSameLevelDiv rule analyse big since hTurn tailFromTurn side spec mode = false := by
  unfold TurnWithoutSameLevelDiv
  dsimp only [Id.run, pure]
  cases analyse big hTurn with
  | none => rfl
  | some f =>
    cases hg : analyse big (hTurn ++ tailFromTurn) with
    | none => rfl
    | some g =>
      cases analyse (big - 1) (hTurn ++ tailFromTurn) with
      | none => rfl
      | some sub => simp [hnoOld g hg]

/-- C1a 空尾退化：当锚点之后延拓为空（`ctx.h.drop (turn + 1) ++ ctx.tail = []`）时，
`SmallDivTriggersBigTurn` 恒为 `false`，从而 `C1a` 必返回 `none`。 -/
theorem c1a_empty_tail_at_turn_none (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (ctx : DynamicsCtx) (side : Dir) (cut : Nat) (prevSeg : Seg ℚ)
    (hprev : d.steps[cut - 3]? = some prevSeg)
    (hempty : ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail = []) :
    secondStrengthWith cfgC1a d judge consol subCtx? (some ctx) side cut = none := by
  unfold secondStrengthWith cfgC1a evalFullAnchor
  by_cases hcut : cut < 3
  · simp [hcut]
  · simp only [hcut, ↓reduceIte, hprev, hempty]
    have hsf : SmallDivTriggersBigTurn ctx.rule ctx.analyse ctx.small d.depth ctx.subSince
        prevSeg.source.last (ctx.h.take (prevSeg.source.last + 1)) [] side.flip ctx.subSpec ctx.mode = false := by
      unfold SmallDivTriggersBigTurn
      simp
    simp [hsf]

/-- C1a 与 C1b 的事后结构性卡点：在当下延拓 `ctx.h ++ ctx.tail` 上，若锚前段终点已落入 `ctx.h`
（`prevSeg.source.last < ctx.h.length`）且分析器给出的本级分解 `g.stage` 在 `turn` 之后尚无已完成的后继块
（即 `oldTrend? g.stage side.flip turn = none`），则无论小级背驰与回试条件如何，C1a 与 C1b 均必返回 `none`。 -/
theorem c1a_c1b_no_post_turn_block_none (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (ctx : DynamicsCtx) (side : Dir) (cut : Nat) (prevSeg : Seg ℚ)
    (hprev : d.steps[cut - 3]? = some prevSeg)
    (hobs : prevSeg.source.last < ctx.h.length)
    (hnoOld : ∀ g, ctx.analyse d.depth (ctx.h ++ ctx.tail) = some g →
      oldTrend? g.stage side.flip prevSeg.source.last = none) :
    secondStrengthWith cfgC1a d judge consol subCtx? (some ctx) side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? (some ctx) side cut = none := by
  have hcat : ctx.h.take (prevSeg.source.last + 1) ++
      (ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail) = ctx.h ++ ctx.tail := by
    rw [← List.append_assoc, List.take_append_drop]
  have hnoOld' : ∀ g, ctx.analyse d.depth (ctx.h.take (prevSeg.source.last + 1) ++
      (ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail)) = some g →
      oldTrend? g.stage side.flip prevSeg.source.last = none := by
    generalize hEq : ctx.h.take (prevSeg.source.last + 1) ++
      (ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail) = hAll
    have hEq2 : hAll = ctx.h ++ ctx.tail := hEq.symm.trans hcat
    subst hEq2
    exact hnoOld
  constructor
  · unfold secondStrengthWith cfgC1a evalFullAnchor
    by_cases hcut : cut < 3
    · simp [hcut]
    · simp only [hcut, ↓reduceIte, hprev]
      have hsf := smallDivTriggersBigTurn_false_of_oldTrend_none ctx.rule ctx.analyse
        ctx.small d.depth ctx.subSince prevSeg.source.last
        (ctx.h.take (prevSeg.source.last + 1)) (ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail)
        side.flip ctx.subSpec ctx.mode hnoOld'
      simp [hsf]
  · unfold secondStrengthWith cfgC1b evalFullAnchor
    by_cases hcut : cut < 3
    · simp [hcut]
    · simp only [hcut, ↓reduceIte, hprev]
      have heq : (ctx.h.take (prevSeg.source.last + 1)).length - 1 = prevSeg.source.last := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
        omega
      have htn := turnWithoutSameLevelDiv_false_of_oldTrend_none ctx.rule ctx.analyse
        d.depth ctx.bigSince
        (ctx.h.take (prevSeg.source.last + 1)) (ctx.h.drop (prevSeg.source.last + 1) ++ ctx.tail)
        side.flip ctx.bigSpec ctx.mode (by intro g hg; rw [heq]; exact hnoOld' g hg)
      simp [htn]

end OnlineCausality

/-! ### 3. 与主干 `secondStrength?` 在「本级一类点为真」时的一致域 -/

section AgreementWithMain

variable {P : Type u} [LinearOrder P]

/-- `firstPoint` 为真必蕴含去背驰门的完成趋势锚 `completedTurnNoDiv` 为真。 -/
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

/-- `firstPoint d judge side (cut - 2) = true` 且 `3 ≤ cut` 必蕴含 `localTurnAnchor d side cut = true`
（因 `firstPoint` 已检验 `d.closingDir? (cut - 3) = some side.flip`）。 -/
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

/-- `firstPoint d judge side cut = true` 必蕴含 `d.recent 0 cut` 非空（因为末完成块至少有两个中枢，
末枢 `z` 已在账本 `d.ledger.centers` 中且满足 `z.start + 3 ≤ z.stop < cut`）。 -/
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

/-- 一致域定理 1（无条件于 `firstPoint = true`）：
当 `firstPoint d judge side (cut - 2) = true` 时，C6（局部锚 + 纯位置版 + 中阴门）与主干 `secondStrength?` 逐点相等。 -/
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

/-- 一致域定理 2：当 `firstPoint d judge side (cut - 2) = true` 且回试满足 `053:28` 回试门
（不创新极值或盘整背驰）时，C5a 与主干 `secondStrength?` 逐点相等。 -/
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

/-- 一致域定理 3：当 `firstPoint d judge side (cut - 2) = true` 且回试满足 `053:28` 回试门时，
C3（无背驰门本级完成趋势锚）与主干 `secondStrength?` 逐点相等。 -/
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

/-- 一致域定理 4：当 `firstPoint d judge side (cut - 2) = true`、首段回拉进入或越过前枢边界
且回试不创新极值时，C4a（`072:42` 形态学回拉中枢 + 中阴门）与主干 `secondStrength?` 逐点相等。 -/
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

/-- 一致域定理 5：当 `firstPoint = true` 且存在对齐的次级一类点锚时，C2aPos 与主干 `secondStrength?` 逐点相等。 -/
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

/-- 一致域定理 6（组合入口）：`secondStrengthCombined altCfg` 在主干 `secondStrength? = some s` 时
无条件保持原结果 `some s`。 -/
theorem secondStrengthCombined_eq_main_of_some (altCfg : SecondConfig) (d : Decomposition ℚ)
    (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat) (s : SecondStrength)
    (hm : secondStrength? d judge side cut = some s) :
    secondStrengthCombined altCfg d judge consol subCtx? dynCtx? side cut = some s := by
  unfold secondStrengthCombined
  rw [hm]

end AgreementWithMain

/-! ### 4. 与 `thirdPoint`、`oscillationPoint` 的同分解互斥，以及深度 0 次级锚恒空 -/

section DisjointnessAndDepthZero

variable {P : Type u} [LinearOrder P]

/-- 凡带 `PhasePolicy.requireTransition` 的纯序核候选，返回 `some` 必蕴含 `phaseAt d cut = some .transition`。 -/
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

/-- 凡带 `PhasePolicy.requireTransition` 的完整候选，返回 `some` 必蕴含 `phaseAt d cut = some .transition`。 -/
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

/-- 同分解互斥定理（第三类买卖点）：在同一分解 `d`（固定 `d.origin`）与同一切点 `cut` 上，
任何带中阴门的纯序核候选（含 `C0`、`C2a`、`C2aPos`、`C3`、`C4a`、`C5a`、`C6`）
与任意方向的 `thirdPoint d s' cut` 严格互斥。 -/
theorem secondPointCore_requireTransition_disjoint_thirdPoint (cfg : CoreSecondConfig)
    (hph : cfg.phase = .requireTransition)
    (d : Decomposition P) (judge : StrengthJudge P) (consol : RetestConsolJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side s' : Dir) (cut : Nat)
    (h : secondPointCore cfg d judge consol subCtx? side cut = true) :
    thirdPoint d s' cut = false := by
  have hp := secondPointCore_requireTransition_phase cfg hph d judge consol subCtx? side cut h
  unfold thirdPoint
  simp [hp]

/-- 同分解互斥定理（中枢震荡买卖点）：在同一分解 `d` 与同一切点 `cut` 上，
任何带中阴门的纯序核候选与任意方向的 `oscillationPoint d s' cut` 严格互斥。 -/
theorem secondPointCore_requireTransition_disjoint_oscillationPoint (cfg : CoreSecondConfig)
    (hph : cfg.phase = .requireTransition)
    (d : Decomposition P) (judge : StrengthJudge P) (consol : RetestConsolJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side s' : Dir) (cut : Nat)
    (h : secondPointCore cfg d judge consol subCtx? side cut = true) :
    oscillationPoint d s' cut = false := by
  have hp := secondPointCore_requireTransition_phase cfg hph d judge consol subCtx? side cut h
  unfold oscillationPoint
  simp [hp]

/-- 完整入口族同分解互斥定理（覆盖 `C1a`、`C1b`、`C2b` 等所有 `requireTransition` 候选）。 -/
theorem secondPointWith_requireTransition_disjoint_third_and_osc (cfg : SecondConfig)
    (hph : cfg.phase = .requireTransition)
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side s' : Dir) (cut : Nat)
    (h : secondPointWith cfg d judge consol subCtx? dynCtx? side cut = true) :
    thirdPoint d s' cut = false ∧ oscillationPoint d s' cut = false := by
  have hp := secondPointWith_requireTransition_phase cfg hph d judge consol subCtx? dynCtx? side cut h
  exact ⟨by unfold thirdPoint; simp [hp], by unfold oscillationPoint; simp [hp]⟩

/-- 深度 0 次级锚恒空定理：在 `d.depth = 0` 上不存在满足 `small < d.depth` 的自然数，
因此 `C2a`、`C2aPos`、`C2b` 在深度 0 上恒返回 `none`。 -/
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

/-! ### 5. #2555 四条恒假规则上的不可达定理（`C0`、`C3`、`C1a`、`C1b` 及同规则 `C2a`） -/

section RuleImpossibility

private theorem rank_none_implies_completed_nil {P : Type u} [LinearOrder P]
    (d : Decomposition P)
    (hnone : ∀ past i j, d.rule.rank d.depth d.steps past i j = none) :
    d.ledger.completed = [] := by
  cases hc : d.ledger.completed with
  | nil => rfl
  | cons b bs =>
    exfalso
    have hal := d.ledger.aligned
    rw [hc] at hal
    have hne : (d.marks.zip d.marks.tail) ≠ [] := by
      intro hem; rw [hem] at hal; simp at hal
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨k, hk, _⟩ := List.mem_iff_getElem.mp hp
    have hqmem : ((d.marks.zip d.marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk) ∈
        (d.marks.zip d.marks.tail).zipIdx := List.getElem_mem _
    have hleg := d.ledger.legal _ hqmem
    rw [hnone] at hleg
    simp at hleg

private theorem no_trend_completed_implies_completedTurnNoDiv_false {P : Type u} [LinearOrder P]
    (d : Decomposition P) (side : Dir) (cut : Nat)
    (hno : ∀ b ∈ d.ledger.completed,
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend) :
    completedTurnNoDiv d side cut = false := by
  unfold completedTurnNoDiv
  cases side with
  | up =>
    dsimp only
    rw [Bool.and_eq_false_iff]
    right
    rw [List.any_eq_false]
    intro b hb
    simp [(hno b hb).2]
  | down =>
    dsimp only
    rw [Bool.and_eq_false_iff]
    right
    rw [List.any_eq_false]
    intro b hb
    simp [(hno b hb).1]

private theorem no_trend_completed_implies_oldTrend_none
    (d : Decomposition ℚ) (side : Dir) (turn : Nat)
    (hno : ∀ b ∈ d.ledger.completed,
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend) :
    oldTrend? d side turn = none := by
  unfold oldTrend?
  have hfind : (d.ledger.completed.zip d.ledger.completed.tail).find? (fun p =>
      decide (p.1.stop = p.2.first ∧ classifyTrend p.1 = some (DivGeometry.trendKind side)) &&
        (classifyTrend p.2).any (fun kind => kind != DivGeometry.trendKind side) &&
        d.steps[p.1.stop - 1]?.any (fun s => s.source.last == turn)) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have hp1 : p.1 ∈ d.ledger.completed := (List.of_mem_zip hp).1
    have hnt := hno p.1 hp1
    have hne : classifyTrend p.1 ≠ some (DivGeometry.trendKind side) := by
      cases side with
      | up => exact hnt.1
      | down => exact hnt.2
    simp [hne]
  change (Option.bind ((d.ledger.completed.zip d.ledger.completed.tail).find? _) _) = none
  rw [hfind]
  rfl

/-- 辅助：`completedTurnNoDiv d side cut = true` 蕴含 `firstPointWith readClose (fun _ _ => some side.flip) d (fun _ _ _ _ => true) side cut = true`。 -/
theorem completedTurnNoDiv_implies_firstPointWith_true {P : Type u} [LinearOrder P]
    (d : Decomposition P) (side : Dir) (cut : Nat)
    (h : completedTurnNoDiv d side cut = true) :
    firstPointWith readClose (fun _ _ => some side.flip) d (fun _ _ _ _ => true) side cut = true := by
  unfold completedTurnNoDiv at h
  unfold firstPointWith readClose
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
          simp only [hrev, hcl, hp, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
          refine ⟨⟨⟨h2.1.1, h2.1.2.1, h2.1.2.2⟩, h2.2⟩, ?_⟩
          rw [List.any_eq_true]
          have hpos : 0 < z.start - prev.stop := by omega
          have hprevIn : prev ∈ b.centers := by
            have : prev ∈ b.centers.reverse := by rw [hrev]; exact List.mem_cons_of_mem _ List.mem_cons_self
            exact List.mem_reverse.mp this
          have hprevStopLt : prev.stop < d.steps.length := by
            have hbi := b.inside prev hprevIn
            have hzIn : z ∈ b.centers := by
              have : z ∈ b.centers.reverse := by rw [hrev]; exact List.mem_cons_self
              exact List.mem_reverse.mp this
            have hzi := b.inside z hzIn
            have hbb := b.bounded.2
            have hzsz : z.start + 3 ≤ z.stop := by unfold Center.stop Center.cover; simp
            have := hbi.2.1
            omega
          refine ⟨0, List.mem_range.mpr hpos, ?_⟩
          have hget : d.steps[prev.stop + 0]? = some (d.steps[prev.stop]'hprevStopLt) := by
            simp [List.getElem?_eq_getElem hprevStopLt]
          rw [hget]
          simp [h2.1.2.2]

/-- 辅助：`sameLevelRule k sub` 在层深 `k` 上每个完成块长度为 3，故至多含 1 个中枢，无趋势块。 -/
private theorem sameLevel_atDepth_no_trend {P : Type u} [LinearOrder P]
    (atD : Nat) (sub : BlockRule.{u}) (d : Decomposition P)
    (hrule : d.rule = sameLevelRule atD sub) (hd : d.depth = atD) :
    ∀ b ∈ d.ledger.completed,
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend := by
  intro b hb
  have hlen : b.stop = b.first + 3 := by
    have hmemMap : (b.first, b.stop) ∈ d.ledger.completed.map (fun x => (x.first, x.stop)) :=
      List.mem_map.mpr ⟨b, hb, rfl⟩
    rw [d.ledger.aligned] at hmemMap
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmemMap
    have hqmem := List.getElem_mem (l := (d.marks.zip d.marks.tail).zipIdx) (n := k) (by rw [List.length_zipIdx]; exact hk)
    have hleg := d.ledger.legal _ hqmem
    simp only [List.getElem_zipIdx, hget, hrule, hd, sameLevelRule, Nat.lt_irrefl, ↓reduceIte,
      beq_self_eq_true, Bool.true_and] at hleg
    by_cases heq : b.stop = b.first + 3
    · exact heq
    · simp [heq] at hleg
  cases hcs : b.centers with
  | nil => simp [classifyTrend, hcs]
  | cons c1 rest =>
    cases rest with
    | nil => simp [classifyTrend, hcs]
    | cons c2 rest2 =>
      exfalso
      have hc1 := b.inside c1 (by rw [hcs]; exact List.mem_cons_self)
      have hc2 := b.inside c2 (by rw [hcs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hord := b.ordered
      rw [hcs, List.pairwise_cons] at hord
      have h12 : c1.stop ≤ c2.start := hord.1 c2 List.mem_cons_self
      have hsz1 : c1.start + 3 ≤ c1.stop := by unfold Center.stop Center.cover; simp
      have hsz2 : c2.start + 3 ≤ c2.stop := by unfold Center.stop Center.cover; simp
      omega

/-- 辅助：`sameLevelSearchLeadRule atD sub` 在层深 `atD` 上每个完成块结束于最早种子 `s + 3`，至多含 1 个中枢，无趋势块。 -/
private theorem sameLevelSearchLead_atDepth_no_trend {P : Type u} [LinearOrder P]
    (atD : Nat) (sub : BlockRule.{u}) (d : Decomposition P)
    (hrule : d.rule = sameLevelSearchLeadRule atD sub) (hd : d.depth = atD) :
    ∀ b ∈ d.ledger.completed,
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend := by
  intro b hb
  cases hcs : b.centers with
  | nil => simp [classifyTrend, hcs]
  | cons c1 rest =>
    cases rest with
    | nil => simp [classifyTrend, hcs]
    | cons c2 rest2 =>
      exfalso
      have hmemMap : (b.first, b.stop) ∈ d.ledger.completed.map (fun x => (x.first, x.stop)) :=
        List.mem_map.mpr ⟨b, hb, rfl⟩
      rw [d.ledger.aligned] at hmemMap
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmemMap
      have hqmem := List.getElem_mem (l := (d.marks.zip d.marks.tail).zipIdx) (n := k) (by rw [List.length_zipIdx]; exact hk)
      have hleg := d.ledger.legal _ hqmem
      simp only [List.getElem_zipIdx, hget, hrule, hd, sameLevelSearchLeadRule, Nat.lt_irrefl,
        ↓reduceIte, beq_self_eq_true] at hleg
      cases hfs : firstSeedFrom d.steps b.first with
      | none => simp [hfs] at hleg
      | some s =>
        simp only [hfs] at hleg
        have hstopEq : b.stop = s + 3 := by
          by_cases he : b.stop = s + 3
          · exact he
          · simp [he] at hleg
        have hc1 := b.inside c1 (by rw [hcs]; exact List.mem_cons_self)
        have hc2 := b.inside c2 (by rw [hcs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hord := b.ordered
        rw [hcs, List.pairwise_cons] at hord
        have h12 : c1.stop ≤ c2.start := hord.1 c2 List.mem_cons_self
        have hsz1 : c1.start + 3 ≤ c1.stop := by unfold Center.stop Center.cover; simp
        have hsz2 : c2.start + 3 ≤ c2.stop := by unfold Center.stop Center.cover; simp
        have hinfo := firstSeedFrom_info hfs
        have hnoEarlier : s ≤ c1.start := by
          by_contra hlt
          have hno := hinfo.2.2 c1.start hc1.1 (by omega)
          have hlen3 : c1.start + 3 ≤ d.steps.length := by have := b.bounded.2; omega
          have hex3 : d.steps.extract c1.start (c1.start + 3) = [c1.a, c1.b, c1.c] := by
            have ht := congrArg (List.take 3) hc1.2.2
            have htk : (d.steps.extract c1.start c1.stop).take 3 = d.steps.extract c1.start (c1.start + 3) := by
              simp only [List.extract, List.take_take]; congr 1; omega
            rw [htk] at ht; simpa [Center.cover] using ht
          have hw : (Center.window? d.steps c1.start (c1.start + 3)).isSome = true := by
            unfold Center.window?
            simp only [show ¬ (c1.start + 3 > d.steps.length) by omega, ↓reduceIte, hex3]
            rw [dite_eq_left c1.seed]
            have hem : ∀ x ∈ ([] : List (Seg P)),
                overlaps (⟨(seedBounds c1.a c1.b c1.c).1, (seedBounds c1.a c1.b c1.c).2, c1.seed⟩ : Bar P) x.range := by simp
            rw [dite_eq_left hem]; rfl
          rw [hw] at hno; contradiction
        omega

private theorem win_start_stop_aux {P : Type u} [LinearOrder P] {xs : List (Seg P)} {s j : Nat} {z : Center P}
    (h : Center.window? xs s j = some z) :
    z.start = s ∧ z.stop = j ∧ xs.extract s j = z.cover ∧ j ≤ xs.length := by
  have hwf := win_fields h
  have hstart : z.start = s := by
    unfold Center.window? at h
    split at h
    · contradiction
    · cases hex : xs.extract s j with
      | nil => simp [hex] at h
      | cons a l1 =>
        cases l1 with
        | nil => simp [hex] at h
        | cons b l2 =>
          cases l2 with
          | nil => simp [hex] at h
          | cons c tail =>
            simp only [hex] at h
            split at h
            · split at h
              · simp at h; subst h; rfl
              · contradiction
            · contradiction
  have hstop : z.stop = j := by
    have hlen := congrArg List.length hwf.1
    simp only [List.extract, List.length_take, List.length_drop, Center.stop, hstart] at hlen ⊢
    omega
  exact ⟨hstart, hstop, hwf.1, hwf.2.2⟩

private theorem zZone_contains_a_aux {P : Type} [LinearOrder P] (z : Center P) :
    z.zZone.hull.lo ≤ z.a.range.lo ∧ z.a.range.hi ≤ z.zZone.hull.hi := by
  have hfold : ∀ (acc : CoreHull P) (xs : List (Seg P)) (x : Seg P),
      (x ∈ xs → (xs.foldl (fun u v => ⟨u.core,
          ⟨min u.hull.lo v.range.lo, max u.hull.hi v.range.hi,
            le_trans (min_le_left _ _) (le_trans u.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) u.inside.1, le_trans u.inside.2 (le_max_left _ _)⟩) acc).hull.lo ≤ x.range.lo ∧
        x.range.hi ≤ (xs.foldl (fun u v => ⟨u.core,
          ⟨min u.hull.lo v.range.lo, max u.hull.hi v.range.hi,
            le_trans (min_le_left _ _) (le_trans u.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) u.inside.1, le_trans u.inside.2 (le_max_left _ _)⟩) acc).hull.hi) ∧
      ((xs.foldl (fun u v => ⟨u.core,
          ⟨min u.hull.lo v.range.lo, max u.hull.hi v.range.hi,
            le_trans (min_le_left _ _) (le_trans u.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) u.inside.1, le_trans u.inside.2 (le_max_left _ _)⟩) acc).hull.lo ≤ acc.hull.lo ∧
        acc.hull.hi ≤ (xs.foldl (fun u v => ⟨u.core,
          ⟨min u.hull.lo v.range.lo, max u.hull.hi v.range.hi,
            le_trans (min_le_left _ _) (le_trans u.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) u.inside.1, le_trans u.inside.2 (le_max_left _ _)⟩) acc).hull.hi) := by
    intro acc xs x
    induction xs generalizing acc with
    | nil => exact ⟨(fun hx => nomatch hx), ⟨le_rfl, le_rfl⟩⟩
    | cons y ys ih =>
      simp only [List.foldl_cons]
      set acc' : CoreHull P := ⟨acc.core,
        ⟨min acc.hull.lo y.range.lo, max acc.hull.hi y.range.hi,
          le_trans (min_le_left _ _) (le_trans acc.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) acc.inside.1, le_trans acc.inside.2 (le_max_left _ _)⟩
      obtain ⟨ih1, ih2⟩ := ih acc'
      refine ⟨?_, ⟨le_trans ih2.1 (min_le_left _ _), le_trans (le_max_left _ _) ih2.2⟩⟩
      intro hx
      rcases List.mem_cons.mp hx with rfl | hy
      · exact ⟨le_trans ih2.1 (min_le_right _ _), le_trans (le_max_right _ _) ih2.2⟩
      · exact ih1 hy
  exact (hfold ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs z.a).1 (by simp [Center.zSegs, Center.cover])

private theorem firstBreakOrExpand?_stop_le_aux {P : Type} [LinearOrder P]
    {xs : List (Seg P)} {seed stop : Nat} {reqThird flag : Bool}
    (h : firstBreakOrExpand? xs seed reqThird = some (stop, flag)) :
    ∃ z0 : Center P,
      Center.window? xs seed (seed + extRun xs seed) = some z0 ∧
      stop ≤ z0.stop := by
  unfold firstBreakOrExpand? at h
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at h
  | some z0 =>
    simp only [hw, bind, Option.bind] at h
    cases hnxt : xs[z0.stop]? with
    | none => simp [hnxt] at h
    | some nxt =>
      simp only [hnxt] at h
      split at h
      · simp at h
      · rename_i hnotext
        simp only [decide_eq_true_eq] at hnotext
        obtain ⟨_, k, _, _, hk, _⟩ := List.findSome?_eq_some_iff.mp h
        cases hlv : xs[k]? with
        | none => simp [hlv] at hk
        | some leave =>
          simp only [hlv] at hk
          cases hbk : xs[k + 1]? with
          | none => simp [hbk] at hk
          | some back =>
            simp only [hbk] at hk
            refine ⟨z0, rfl, ?_⟩
            cases hth : z0.thirdAt back.dir.flip xs k with
            | true =>
              simp only [hth, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
              unfold Center.thirdAt at hth
              simp only [Bool.and_eq_true, beq_iff_eq] at hth
              have hsh : z0.thirdShapeAt back.dir.flip xs k = true :=
                (List.find?_eq_some_iff_append.mp hth.2).1
              unfold Center.thirdShapeAt at hsh
              simp only [Bool.and_eq_true, hlv, hbk] at hsh
              cases hdir : back.dir.flip with
              | up =>
                simp only [hdir, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh hk
                rcases hsh.2.1 with h1 | ⟨h2, hgap⟩
                · rw [← hk.1]; split <;> omega
                · rw [← hk.1]; simp [hgap, h2]
              | down =>
                simp only [hdir, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh hk
                rcases hsh.2.1 with h1 | ⟨h2, hgap⟩
                · rw [← hk.1]; split <;> omega
                · rw [← hk.1]; simp [hgap, h2]
            | false =>
              simp only [hth, Bool.false_eq_true, ↓reduceIte] at hk
              cases hdir : back.dir.flip with
              | up =>
                simp only [hdir] at hk
                split at hk
                · rename_i hexp
                  simp only [Option.some.injEq, Prod.mk.injEq] at hk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hexp
                  have hkle : k ≤ z0.stop := hexp.1.1.1.2
                  by_cases hkeq : k = z0.stop
                  · subst hkeq
                    rw [hnxt] at hlv; cases hlv
                    have hnotov : ¬ overlaps z0.core nxt.range := hnotext
                    unfold overlaps at hnotov
                    have hcr : z0.core.hi < nxt.range.hi := hexp.1.2
                    have hgap : z0.leavesUp nxt := by
                      unfold Center.leavesUp strictAbove
                      by_contra hle
                      have h1 : nxt.range.lo ≤ z0.core.hi := not_lt.mp hle
                      have h2 : z0.core.lo ≤ nxt.range.hi := le_trans z0.core.ordered (le_of_lt hcr)
                      exact hnotov (max_le (le_min z0.core.ordered h2) (le_min h1 nxt.range.ordered))
                    rw [← hk.1]; simp [hgap]
                  · rw [← hk.1]; split <;> omega
                · contradiction
              | down =>
                simp only [hdir] at hk
                split at hk
                · rename_i hexp
                  simp only [Option.some.injEq, Prod.mk.injEq] at hk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hexp
                  have hkle : k ≤ z0.stop := hexp.1.1.1.2
                  by_cases hkeq : k = z0.stop
                  · subst hkeq
                    rw [hnxt] at hlv; cases hlv
                    have hnotov : ¬ overlaps z0.core nxt.range := hnotext
                    unfold overlaps at hnotov
                    have hcr : nxt.range.lo < z0.core.lo := hexp.1.2
                    have hgap : z0.leavesDown nxt := by
                      unfold Center.leavesDown strictBelow
                      by_contra hle
                      have h1 : z0.core.lo ≤ nxt.range.hi := not_lt.mp hle
                      have h2 : nxt.range.lo ≤ z0.core.hi := le_trans (le_of_lt hcr) z0.core.ordered
                      exact hnotov (max_le (le_min z0.core.ordered h1) (le_min h2 nxt.range.ordered))
                    rw [← hk.1]; simp [hgap]
                  · rw [← hk.1]; split <;> omega
                · contradiction

/-- 辅助：`noCapRule` 下任意持证分解（宇宙 0）均无趋势完成块（`classifyTrend b` 既非 `some .uptrend` 亦非 `some .downtrend`）。 -/
theorem noCap_no_trend {P : Type} [LinearOrder P] (d : Decomposition P)
    (hrule : d.rule = noCapRule) :
    ∀ b ∈ d.ledger.completed,
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend := by
  intro b hb
  have hmem_pair : (b.first, b.stop) ∈ d.marks.zip d.marks.tail := by
    rw [← d.ledger.aligned]; exact List.mem_map_of_mem hb
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem_pair
  have hleg := d.ledger.legal (((d.marks.zip d.marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk))
    (List.getElem_mem _)
  simp only [List.getElem_zipIdx, hget, hrule, noCapRule] at hleg
  have hcomp : completesUncapped d.steps b.first b.stop = true := by
    by_cases h : completesUncapped d.steps b.first b.stop = true
    · exact h
    · simp [h] at hleg
  unfold completesUncapped at hcomp
  cases hf : firstSeedFrom d.steps b.first with
  | none => simp [hf] at hcomp
  | some seed =>
    simp only [hf] at hcomp
    cases hon : firstOnlineBreakOrExpand? d.steps seed false with
    | none => simp [hon] at hcomp
    | some res =>
      simp only [hon, Option.map_some, beq_iff_eq] at hcomp
      unfold firstOnlineBreakOrExpand? at hon
      obtain ⟨_, t, _, _, hft, _⟩ := List.findSome?_eq_some_iff.mp hon
      have hft' : firstBreakOrExpand? (d.steps.take t) seed false = some (b.stop, res.2) := by
        cases res with
        | mk r1 r2 =>
          simp only [Option.some.injEq] at hcomp
          subst hcomp
          exact hft
      obtain ⟨z0, hz0, hstople⟩ := firstBreakOrExpand?_stop_le_aux hft'
      have hinfo := firstSeedFrom_info hf
      have hz0_ss := win_start_stop_aux hz0
      have hz0_stop : z0.stop = seed + extRun (d.steps.take t) seed := hz0_ss.2.1
      cases hcs : b.centers with
      | nil => simp [classifyTrend, hcs]
      | cons c0 rest =>
        cases rest with
        | nil => simp [classifyTrend, hcs]
        | cons c1 rest2 =>
          have hc0_in := b.inside c0 (by simp [hcs])
          have hc1_in := b.inside c1 (by simp [hcs])
          have hord := (List.pairwise_cons.mp (hcs ▸ b.ordered)).1 c1 (by simp)
          have hge_seed : ∀ c ∈ b.centers, seed ≤ c.start := by
            intro c hc
            by_contra hlt
            have hc_in := b.inside c hc
            have hno := hinfo.2.2 c.start hc_in.1 (by omega)
            have hw : (Center.window? d.steps c.start (c.start + 3)).isSome = true := by
              have hclen : c.start + 3 ≤ c.stop := by simp [Center.stop, Center.cover]
              have hlen3 : c.start + 3 ≤ d.steps.length := by have := b.bounded.2; omega
              have hex3 : d.steps.extract c.start (c.start + 3) = [c.a, c.b, c.c] := by
                have ht := congrArg (List.take 3) hc_in.2.2
                have htk : (d.steps.extract c.start c.stop).take 3 = d.steps.extract c.start (c.start + 3) := by
                  simp only [List.extract, List.take_take]; congr 1; omega
                rw [htk] at ht; simpa [Center.cover] using ht
              unfold Center.window?
              simp only [show ¬ (c.start + 3 > d.steps.length) by omega, ↓reduceIte, hex3]
              rw [dite_eq_left c.seed]
              have hem : ∀ x ∈ ([] : List (Seg P)),
                  overlaps (⟨(seedBounds c.a c.b c.c).1, (seedBounds c.a c.b c.c).2, c.seed⟩ : Bar P) x.range := by simp
              rw [dite_eq_left hem]; rfl
            rw [hw] at hno; contradiction
          have hc0_ge : seed ≤ c0.start := hge_seed c0 (by simp [hcs])
          have hseed_lt_stop : seed + 3 ≤ b.stop := by
            have hc0_len : c0.start + 3 ≤ c0.stop := by simp [Center.stop, Center.cover]
            omega
          have hcan_seed : CanSeedCenter d.steps seed = true := canSeedCenter_of_window3 hinfo.2.1
          have hacc := b.accounted seed (List.mem_range.mpr (by omega)) hinfo.1 hseed_lt_stop hcan_seed
          obtain ⟨cm, hcm_mem, hcm_ov⟩ := List.any_eq_true.mp hacc
          simp only [decide_eq_true_eq] at hcm_ov
          have hc0_lt3 : c0.start < seed + 3 := by
            rw [hcs] at hcm_mem
            rcases List.mem_cons.mp hcm_mem with rfl | hcm_rest
            · exact hcm_ov.2
            · have hle := (List.pairwise_cons.mp (hcs ▸ b.ordered)).1 cm hcm_rest
              have hc0_len : c0.start + 3 ≤ c0.stop := by simp [Center.stop, Center.cover]
              omega
          have hz0_ex : (d.steps.take t).extract seed z0.stop = z0.cover := hz0_stop ▸ hz0_ss.2.2.1
          have hz0_len : z0.stop ≤ (d.steps.take t).length := hz0_stop ▸ hz0_ss.2.2.2
          have hz0_le_t : z0.stop ≤ t := by simp only [List.length_take] at hz0_len; omega
          have hz0_le_steps : z0.stop ≤ d.steps.length := by simp only [List.length_take] at hz0_len; omega
          have hz0_ge3 : seed + 3 ≤ z0.stop := by
            have h1 := hz0_ss.1
            have h2 : z0.start + 3 ≤ z0.stop := by simp [Center.stop, Center.cover]
            omega
          have hget_z0 : ∀ idx (_ : seed ≤ idx) (hi2 : idx < z0.stop),
              d.steps[idx]'(by omega) ∈ z0.cover := by
            intro idx hi1 hi2
            rw [← hz0_ex]
            have hidx_len : idx - seed < ((d.steps.take t).extract seed z0.stop).length := by
              simp only [List.extract, List.length_take, List.length_drop]; omega
            have hget_eq : ((d.steps.take t).extract seed z0.stop)[idx - seed]'hidx_len =
                d.steps[idx]'(by omega) := by
              simp only [List.extract, List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [← hget_eq]
            exact List.getElem_mem hidx_len
          have hget_c : ∀ (c : Center P) (hc : c ∈ b.centers),
              c.a = d.steps[c.start]'(by
                have hci := b.inside c hc
                have hcl : c.start + 3 ≤ c.stop := by simp [Center.stop, Center.cover]
                have := b.bounded.2; omega) := by
            intro c hc
            have hci := b.inside c hc
            have h0 := congrArg (fun l => l[0]?) hci.2.2
            have hcl : c.start + 3 ≤ c.stop := by simp [Center.stop, Center.cover]
            have hlen_ex : 0 < (d.steps.extract c.start c.stop).length := by
              simp [List.extract]; have := b.bounded.2; omega
            rw [List.getElem?_eq_getElem hlen_ex] at h0
            simpa [Center.cover, List.extract] using h0.symm
          have hc0_a_eq := hget_c c0 (by simp [hcs])
          have hc1_a_eq := hget_c c1 (by simp [hcs])
          have hz0_in_c0a : c0.a.range.lo ≤ z0.core.lo ∧ z0.core.hi ≤ c0.a.range.hi := by
            have hsub3 : ∀ j (hj : j < 3),
                ((d.steps.take t).extract seed z0.stop)[j]'(by
                  simp only [List.extract, List.length_take, List.length_drop]; omega) =
                d.steps[seed + j]'(by omega) := by
              intro j hj; simp [List.extract]
            have ha0 : z0.a = d.steps[seed]'(by omega) := by
              have h0 := hsub3 0 (by omega)
              simp only [hz0_ex, Center.cover, List.getElem_cons_zero, Nat.add_zero] at h0
              exact h0
            have hb0 : z0.b = d.steps[seed + 1]'(by omega) := by
              have h1 := hsub3 1 (by omega)
              simp only [hz0_ex, Center.cover, List.getElem_cons_succ, List.getElem_cons_zero] at h1
              exact h1
            have hc0_s : z0.c = d.steps[seed + 2]'(by omega) := by
              have h2 := hsub3 2 (by omega)
              simp only [hz0_ex, Center.cover, List.getElem_cons_succ, List.getElem_cons_zero] at h2
              exact h2
            rcases (show c0.start = seed ∨ c0.start = seed + 1 ∨ c0.start = seed + 2 by omega) with h | h | h
            · have heq : c0.a = z0.a := by rw [hc0_a_eq, ha0]; congr 1
              rw [heq]; unfold Center.core Center.seedBounds
              exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (min_le_left _ _) (min_le_left _ _)⟩
            · have heq : c0.a = z0.b := by rw [hc0_a_eq, hb0]; congr 1
              rw [heq]; unfold Center.core Center.seedBounds
              exact ⟨le_trans (le_max_right _ _) (le_max_left _ _), le_trans (min_le_left _ _) (min_le_right _ _)⟩
            · have heq : c0.a = z0.c := by rw [hc0_a_eq, hc0_s]; congr 1
              rw [heq]; unfold Center.core Center.seedBounds
              exact ⟨le_max_right _ _, min_le_right _ _⟩
          have hc1_start_lt : c1.start < z0.stop := by
            have hc1_len : c1.start + 3 ≤ c1.stop := by simp [Center.stop, Center.cover]
            omega
          have hc1_ge : seed ≤ c1.start := hge_seed c1 (by simp [hcs])
          have hc1_in_z0 : c1.a ∈ z0.cover := by
            rw [hc1_a_eq]; exact hget_z0 c1.start hc1_ge hc1_start_lt
          have hc1_ov_z0 : overlaps z0.core c1.a.range := by
            unfold Center.cover at hc1_in_z0
            simp only [List.mem_cons] at hc1_in_z0
            rcases hc1_in_z0 with h | h | h | hmore
            · rw [h]; unfold overlaps Center.core Center.seedBounds
              exact max_le (le_min z0.seed (le_trans z0.seed (le_trans (min_le_left _ _) (min_le_left _ _))))
                (le_min (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) z0.seed) z0.a.range.ordered)
            · rw [h]; unfold overlaps Center.core Center.seedBounds
              exact max_le (le_min z0.seed (le_trans z0.seed (le_trans (min_le_left _ _) (min_le_right _ _))))
                (le_min (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) z0.seed) z0.b.range.ordered)
            · rw [h]; unfold overlaps Center.core Center.seedBounds
              exact max_le (le_min z0.seed (le_trans z0.seed (min_le_right _ _)))
                (le_min (le_trans (le_max_right _ _) z0.seed) z0.c.range.ordered)
            · exact z0.extension c1.a hmore
          have hc0z := zZone_contains_a_aux c0
          have hc1z := zZone_contains_a_aux c1
          have hov1 : c1.zZone.hull.lo ≤ c0.zZone.hull.hi := by
            unfold overlaps at hc1_ov_z0
            have h1 : c1.a.range.lo ≤ z0.core.hi := le_trans (le_max_right _ _) (le_trans hc1_ov_z0 (min_le_left _ _))
            exact le_trans hc1z.1 (le_trans h1 (le_trans hz0_in_c0a.2 hc0z.2))
          have hov2 : c0.zZone.hull.lo ≤ c1.zZone.hull.hi := by
            unfold overlaps at hc1_ov_z0
            have h2 : z0.core.lo ≤ c1.a.range.hi := le_trans (le_max_left _ _) (le_trans hc1_ov_z0 (min_le_right _ _))
            exact le_trans hc0z.1 (le_trans hz0_in_c0a.1 (le_trans h2 hc1z.2))
          have hnotUp : ¬ gapUp c0.zZone.hull c1.zZone.hull := by
            unfold gapUp; exact not_lt_of_ge hov1
          have hnotDn : ¬ gapDown c0.zZone.hull c1.zZone.hull := by
            unfold gapDown; exact not_lt_of_ge hov2
          have hcls : classifyTrend b = none := by
            unfold classifyTrend
            rw [hcs]
            simp [hnotUp, hnotDn]
          simp [hcls]

/-- 辅助：若分析器在 `d.depth` 层产出的每个分解 `g.stage` 都无趋势完成块，则 `C1a` 与 `C1b` 恒为 `none`。 -/
private theorem c1_none_of_no_trend_at_depth
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (hno : ∀ ctx, dynCtx? = some ctx → ∀ hAll g, ctx.analyse d.depth hAll = some g →
      ∀ b ∈ g.stage.ledger.completed,
        classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend) :
    secondStrengthWith cfgC1a d judge consol subCtx? dynCtx? side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? dynCtx? side cut = none := by
  have hc1a : evalFullAnchor .smallDivTurnExPost d judge subCtx? dynCtx? side cut = false := by
    unfold evalFullAnchor
    by_cases hlt : cut < 3
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      cases hdy : dynCtx? with
      | none => rfl
      | some ctx =>
        cases d.steps[cut - 3]? with
        | none => rfl
        | some prev =>
          exact smallDivTriggersBigTurn_false_of_oldTrend_none ctx.rule ctx.analyse
            ctx.small d.depth ctx.subSince prev.source.last
            (ctx.h.take (prev.source.last + 1)) (ctx.h.drop (prev.source.last + 1) ++ ctx.tail)
            side.flip ctx.subSpec ctx.mode
            (fun g hg => no_trend_completed_implies_oldTrend_none g.stage side.flip prev.source.last
              (hno ctx hdy _ g hg))
  have hc1b : evalFullAnchor .turnNoSameDivExPost d judge subCtx? dynCtx? side cut = false := by
    unfold evalFullAnchor
    by_cases hlt : cut < 3
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      cases hdy : dynCtx? with
      | none => rfl
      | some ctx =>
        cases d.steps[cut - 3]? with
        | none => rfl
        | some prev =>
          exact turnWithoutSameLevelDiv_false_of_oldTrend_none ctx.rule ctx.analyse
            d.depth ctx.bigSince
            (ctx.h.take (prev.source.last + 1)) (ctx.h.drop (prev.source.last + 1) ++ ctx.tail)
            side.flip ctx.bigSpec ctx.mode
            (fun g hg => no_trend_completed_implies_oldTrend_none g.stage side.flip _
              (hno ctx hdy _ g hg))
  exact ⟨by unfold secondStrengthWith cfgC1a; simp [hc1a],
         by unfold secondStrengthWith cfgC1b; simp [hc1b]⟩

/-- 规则恒假定理 1：`sameLevelRule 0 sub` 深度 1 上，`C0`（`secondStrength?`）、`C3`、`C1a`、`C1b` 恒为 `none`。 -/
theorem sameLevel0_d1_c0_c3_c1_none (sub : BlockRule.{0})
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelRule 0 sub) (hd : d.depth = 1)
    (hdyn : ∀ ctx, dynCtx? = some ctx → ctx.rule = sameLevelRule 0 sub) :
    secondStrength? d judge side cut = none ∧
    secondStrengthCore cfgC3 d judge consol subCtx? side cut = none ∧
    secondStrengthWith cfgC1a d judge consol subCtx? dynCtx? side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? dynCtx? side cut = none := by
  have hfp : firstPoint d judge side (cut - 2) = false := by
    rw [← firstPointWith_main_eq]
    exact sameLevel0_firstPoint_false sub readClose readOpen d judge side (cut - 2) hrule hd
  have hcomp : d.ledger.completed = [] := by
    apply rank_none_implies_completed_nil d
    intro past i j; rw [hrule, hd]; rfl
  have hc3 : completedTurnNoDiv d side (cut - 2) = false := by
    apply no_trend_completed_implies_completedTurnNoDiv_false
    intro b hb; rw [hcomp] at hb; simp at hb
  have hc1 := c1_none_of_no_trend_at_depth d judge consol subCtx? dynCtx? side cut (by
    intro ctx hdy hAll g _ b hb
    have hgRule : g.stage.rule = sameLevelRule 0 sub := by rw [g.atRule, hdyn ctx hdy]
    have hgDepth : g.stage.depth = 1 := by rw [g.atDepth, hd]
    have hgComp : g.stage.ledger.completed = [] := by
      apply rank_none_implies_completed_nil g.stage
      intro past i j; rw [hgRule, hgDepth]; rfl
    rw [hgComp] at hb; simp at hb)
  refine ⟨main_none_of_not_firstPoint d judge side cut hfp, ?_, hc1.1, hc1.2⟩
  unfold secondStrengthCore cfgC3 evalCoreAnchor; simp [hc3]

/-- 规则恒假定理 2：`sameLevelSearchLeadRule 0 sub` 深度 1 上，`C0`、`C3`、`C1a`、`C1b` 恒为 `none`。 -/
theorem sameLevelSearchLead0_d1_c0_c3_c1_none (sub : BlockRule.{0})
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelSearchLeadRule 0 sub) (hd : d.depth = 1)
    (hdyn : ∀ ctx, dynCtx? = some ctx → ctx.rule = sameLevelSearchLeadRule 0 sub) :
    secondStrength? d judge side cut = none ∧
    secondStrengthCore cfgC3 d judge consol subCtx? side cut = none ∧
    secondStrengthWith cfgC1a d judge consol subCtx? dynCtx? side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? dynCtx? side cut = none := by
  have hfp : firstPoint d judge side (cut - 2) = false := by
    rw [← firstPointWith_main_eq]
    exact sameLevelSearchLead0_firstPoint_false sub readClose readOpen d judge side (cut - 2) hrule hd
  have hcomp : d.ledger.completed = [] := by
    apply rank_none_implies_completed_nil d
    intro past i j; rw [hrule, hd]; rfl
  have hc3 : completedTurnNoDiv d side (cut - 2) = false := by
    apply no_trend_completed_implies_completedTurnNoDiv_false
    intro b hb; rw [hcomp] at hb; simp at hb
  have hc1 := c1_none_of_no_trend_at_depth d judge consol subCtx? dynCtx? side cut (by
    intro ctx hdy hAll g _ b hb
    have hgRule : g.stage.rule = sameLevelSearchLeadRule 0 sub := by rw [g.atRule, hdyn ctx hdy]
    have hgDepth : g.stage.depth = 1 := by rw [g.atDepth, hd]
    have hgComp : g.stage.ledger.completed = [] := by
      apply rank_none_implies_completed_nil g.stage
      intro past i j; rw [hgRule, hgDepth]; rfl
    rw [hgComp] at hb; simp at hb)
  refine ⟨main_none_of_not_firstPoint d judge side cut hfp, ?_, hc1.1, hc1.2⟩
  unfold secondStrengthCore cfgC3 evalCoreAnchor; simp [hc3]

/-- 规则恒假定理 3：`sameLevelSearchLeadRule 1 sub` 深度 1 上，`C0`、`C3`、`C1a`、`C1b` 恒为 `none`。 -/
theorem sameLevelSearchLead1_d1_c0_c3_c1_none (sub : BlockRule.{0})
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelSearchLeadRule 1 sub) (hd : d.depth = 1)
    (hdyn : ∀ ctx, dynCtx? = some ctx → ctx.rule = sameLevelSearchLeadRule 1 sub) :
    secondStrength? d judge side cut = none ∧
    secondStrengthCore cfgC3 d judge consol subCtx? side cut = none ∧
    secondStrengthWith cfgC1a d judge consol subCtx? dynCtx? side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? dynCtx? side cut = none := by
  have hfp : firstPoint d judge side (cut - 2) = false := by
    rw [← firstPointWith_main_eq]
    exact sameLevelSearchLead1_firstPoint_false sub readClose readOpen d judge side (cut - 2) hrule hd
  have hc3 : completedTurnNoDiv d side (cut - 2) = false :=
    no_trend_completed_implies_completedTurnNoDiv_false d side (cut - 2)
      (sameLevelSearchLead_atDepth_no_trend 1 sub d hrule hd)
  have hc1 := c1_none_of_no_trend_at_depth d judge consol subCtx? dynCtx? side cut (by
    intro ctx hdy hAll g _
    exact sameLevelSearchLead_atDepth_no_trend 1 sub g.stage
      (by rw [g.atRule, hdyn ctx hdy]) (by rw [g.atDepth, hd]))
  refine ⟨main_none_of_not_firstPoint d judge side cut hfp, ?_, hc1.1, hc1.2⟩
  unfold secondStrengthCore cfgC3 evalCoreAnchor; simp [hc3]

/-- 规则恒假定理 4：`noCapRule` 任意深度上，`C0`、`C3`、`C1a`、`C1b` 恒为 `none`。 -/
theorem noCap_c0_c3_c1_none
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (hrule : d.rule = noCapRule)
    (hdyn : ∀ ctx, dynCtx? = some ctx → ctx.rule = noCapRule) :
    secondStrength? d judge side cut = none ∧
    secondStrengthCore cfgC3 d judge consol subCtx? side cut = none ∧
    secondStrengthWith cfgC1a d judge consol subCtx? dynCtx? side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? dynCtx? side cut = none := by
  have hfp : firstPoint d judge side (cut - 2) = false := by
    rw [← firstPointWith_main_eq]
    exact noCap_firstPoint_false readClose readOpen d judge side (cut - 2) hrule
  have hc3 : completedTurnNoDiv d side (cut - 2) = false := by
    cases h : completedTurnNoDiv d side (cut - 2) with
    | false => rfl
    | true =>
      have h1 := completedTurnNoDiv_implies_firstPointWith_true d side (cut - 2) h
      have h0 := noCap_firstPoint_false readClose (fun _ _ => some side.flip) d (fun _ _ _ _ => true) side (cut - 2) hrule
      rw [h0] at h1; contradiction
  have hc1 := c1_none_of_no_trend_at_depth d judge consol subCtx? dynCtx? side cut (by
    intro ctx hdy hAll g _
    exact noCap_no_trend g.stage (by rw [g.atRule, hdyn ctx hdy]))
  refine ⟨main_none_of_not_firstPoint d judge side cut hfp, ?_, hc1.1, hc1.2⟩
  unfold secondStrengthCore cfgC3 evalCoreAnchor; simp [hc3]

/-- 同规则 `C2a` 恒假定理：当次级分解 `dSub` 沿用同一规则时，在 `sameLevelRule 0`（深度 1）、
`sameLevelSearchLeadRule 0`（深度 1）与 `noCapRule`（任意深度）上，`C2a` 与 `C2aPos` 亦恒为 `none`。 -/
theorem sameRule_c2a_none_on_three_rules (sub : BlockRule.{0})
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (ctx : SubFirstCtx ℚ) (side : Dir) (cut : Nat)
    (hcases : (d.rule = sameLevelRule 0 sub ∧ d.depth = 1 ∧ ctx.dSub.rule = sameLevelRule 0 sub) ∨
              (d.rule = sameLevelSearchLeadRule 0 sub ∧ d.depth = 1 ∧ ctx.dSub.rule = sameLevelSearchLeadRule 0 sub) ∨
              (d.rule = noCapRule ∧ ctx.dSub.rule = noCapRule)) :
    secondStrengthCore cfgC2a d judge consol (some ctx) side cut = none ∧
    secondStrengthCore cfgC2aPos d judge consol (some ctx) side cut = none := by
  have hsubFalse : subFirstAnchor d ctx side cut = false := by
    unfold subFirstAnchor
    by_cases hlt : cut < 3
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases hdep : ctx.dSub.depth < d.depth
      · have hfpSub : firstPoint ctx.dSub ctx.subJudge side ctx.subCut = false := by
          rcases hcases with ⟨_, hd, hrSub⟩ | ⟨_, hd, hrSub⟩ | ⟨_, hrSub⟩
          · have hdSub0 : ctx.dSub.depth = 0 := by omega
            have hnt := sameLevel_atDepth_no_trend 0 sub ctx.dSub hrSub hdSub0
            cases hfp : firstPoint ctx.dSub ctx.subJudge side ctx.subCut with
            | false => rfl
            | true =>
              have hc := firstPoint_implies_completedTurnNoDiv ctx.dSub ctx.subJudge side ctx.subCut hfp
              have h0 := no_trend_completed_implies_completedTurnNoDiv_false ctx.dSub side ctx.subCut hnt
              rw [h0] at hc; contradiction
          · have hdSub0 : ctx.dSub.depth = 0 := by omega
            have hnt := sameLevelSearchLead_atDepth_no_trend 0 sub ctx.dSub hrSub hdSub0
            cases hfp : firstPoint ctx.dSub ctx.subJudge side ctx.subCut with
            | false => rfl
            | true =>
              have hc := firstPoint_implies_completedTurnNoDiv ctx.dSub ctx.subJudge side ctx.subCut hfp
              have h0 := no_trend_completed_implies_completedTurnNoDiv_false ctx.dSub side ctx.subCut hnt
              rw [h0] at hc; contradiction
          · rw [← firstPointWith_main_eq]
            exact noCap_firstPoint_false readClose readOpen ctx.dSub ctx.subJudge side ctx.subCut hrSub
        simp [hfpSub]
      · simp [hdep]
  constructor
  · unfold secondStrengthCore cfgC2a evalCoreAnchor; simp [hsubFalse]
  · unfold secondStrengthCore cfgC2aPos evalCoreAnchor; simp [hsubFalse]

end RuleImpossibility

end Research2597
