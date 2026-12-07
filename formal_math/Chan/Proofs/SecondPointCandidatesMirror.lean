module

public import Chan.Proofs.SecondPointCandidatesDefs
public import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.SymmetryBasics

/-!
# #2597 二类买卖点候选入口的买卖镜像定理（Refs #2604）

本模块收纳票 #2597 研究稿 `Structure.lean` 第一节的 8 条买卖镜像定理：

1. `firstPoint_mirror`：主干 `Chan.Defs.Signal.firstPoint` 在成对 `IsDualDecomp` 与对应力度回调下的镜像等变
   （证明直接复用主干 `Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror` 与
   `Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq`）。
2. `completedTurnNoDiv_mirror`、`subFirstAnchor_mirror`、`morphPullbackAnchor_mirror`、
   `localTurnAnchor_mirror`：纯序核四类替代锚在 `IsDualDecomp`（及相应双层上下文与力度对应）下的镜像等变。
3. `secondStrengthCore_mirror`：纯序核全族在成对 `IsDualDecomp` 与对应回调、对应次级上下文下的镜像等变。
4. `secondStrength_main_mirror`：主干现行 `Chan.Defs.Signal.secondStrength?` 在宇宙 0 成对 `IsDualDecomp`
   与对应力度回调下的镜像等变。
5. `secondStrengthWith_mirror_of_anchor`：在 `ℚ` 上固定两分解与配置，当起笔方向、阶段、各段端点、
   先导枢核、段包络与回试回调对应，且该切点处的完整锚判定相等时，`secondStrengthWith` 两侧相等。
   本定理不证明 `C1a`、`C1b`、`C2b` 三个动力学锚自动镜像等变，也不构造任意分析器的镜像伴侣；
   非空实例见 `ChanTest.Fm2597AuditCandidatesWitnesses.nonemptyMirror`。
-/

public section

namespace Chan.Proofs.SecondPointCandidatesMirror

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.InterfaceLaws Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersStructure
open Chan.Proofs.SecondPointCandidatesDefs

universe u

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
    gapUp (dualBar a) (dualBar b) ↔ gapDown a b :=
  Chan.Proofs.SymmetryBasics.dualBar_gapUp a b

private theorem gapDown_dualBar (a b : Bar P) :
    gapDown (dualBar a) (dualBar b) ↔ gapUp a b :=
  Chan.Proofs.SymmetryBasics.dualBar_gapDown a b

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

/-- 来源研究稿 `Research2597/Structure.lean`（`firstPoint_mirror`）。
在成对 `IsDualDecomp d d'` 与对应力度回调 `hj` 前提下，主干 `Chan.Defs.Signal.firstPoint` 满足镜像等变。
证明直接复用主干 `Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror` 与
`Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq`。 -/
theorem firstPoint_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k) (side : Dir) (cut : Nat) :
    firstPoint d' jD side.flip cut = firstPoint d jP side cut := by
  rw [← firstPointWith_main_eq, ← firstPointWith_main_eq]
  exact firstPointWith_mirror readClose_mirror readOpen_mirror h hj side cut

/-- 来源研究稿 `Research2597/Structure.lean`（`completedTurnNoDiv_mirror`）。
在成对 `IsDualDecomp d d'` 前提下，候选 C3 锚 `completedTurnNoDiv` 满足镜像等变。 -/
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

/-- 来源研究稿 `Research2597/Structure.lean`（`subFirstAnchor_mirror`）。
在主层与次级均满足 `IsDualDecomp`、次级切点相同且次级力度回调对应前提下，候选 C2a 锚 `subFirstAnchor` 满足镜像等变。 -/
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

/-- 来源研究稿 `Research2597/Structure.lean`（`morphPullbackAnchor_mirror`）。
在成对 `IsDualDecomp d d'` 前提下，候选 C4 锚 `morphPullbackAnchor` 满足镜像等变。 -/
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

/-- 来源研究稿 `Research2597/Structure.lean`（`localTurnAnchor_mirror`）。
在成对 `IsDualDecomp d d'` 前提下，候选 C5 / C6 局部锚 `localTurnAnchor` 满足镜像等变。 -/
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

/-- 来源研究稿 `Research2597/Structure.lean`（`secondStrengthCore_mirror`）。
在成对 `IsDualDecomp d d'`、对应力度回调 `hj`、对应回试回调 `hc` 及对应次级上下文 `hsub` 前提下，
纯序核 `secondStrengthCore cfg` 对任意纯序配置 `cfg` 满足镜像等变。 -/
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

/-- 来源研究稿 `Research2597/Structure.lean`（`secondStrength_main_mirror`）。
在宇宙 0 成对 `IsDualDecomp d d'` 与对应力度回调 `hj` 前提下，主干现行 `Chan.Defs.Signal.secondStrength?`
满足镜像等变。 -/
theorem secondStrength_main_mirror {P : Type} [LinearOrder P]
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k)
    (side : Dir) (cut : Nat) :
    secondStrength? d' jD side.flip cut = secondStrength? d jP side cut := by
  rw [← c0_eq_main d' jD (fun _ _ _ _ => false) none, ← c0_eq_main d jP (fun _ _ _ _ => false) none]
  exact secondStrengthCore_mirror cfgC0 h hj (fun _ _ _ => rfl) trivial side cut

end MirrorEquivariance

/-- 来源研究稿 `Research2597/Structure.lean`（`secondStrengthWith_mirror_of_anchor`）。
完整族在 `ℚ` 上的部件镜像传递定理：固定两分解 `d`、`d'`、配置 `cfg`、买卖侧 `side` 与切点 `cut`，
假设起笔方向反转、当下阶段相等、各段端点与段包络取负反序、先导枢核取负反序、回试回调反侧相等，
并且该切点处 `evalFullAnchor` 的布尔值相等，则 `secondStrengthWith` 两侧输出相等。
本定理不证明 `C1a`、`C1b`、`C2b` 三个动力学锚自动满足 `hanchor`。 -/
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

end Chan.Proofs.SecondPointCandidatesMirror
