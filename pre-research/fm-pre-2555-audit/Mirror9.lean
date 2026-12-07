import More
namespace Audit2555.Mirror9
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Base
open Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.RealEndpoints
open Research2555 Research2555.Structure Audit2555
universe u
section Helpers
variable {P : Type u} [LinearOrder P]
/- 以下私有几何引理复用被审 Structure 的推导，新增的整窗信号证明在 c9Mirror。 -/
private theorem option_map_eq_some_iff_flip (o : Option Dir) (x : Dir) :
    o.map Dir.flip = some x.flip ↔ o = some x := by
  cases o with
  | none => simp
  | some y =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨dir_flip_inj, congrArg Dir.flip⟩
private theorem bar_eq {A : Type u} [LinearOrder A] {x y : Bar A}
    (h1 : x.lo = y.lo) (h2 : x.hi = y.hi) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

private theorem ahead_dual (side : Dir) (x y : P) :
    ahead side.flip (OrderDual.toDual x) (OrderDual.toDual y) = ahead side x y := by
  cases side <;> simp [ahead, Dir.flip, OrderDual.toDual_lt_toDual]

private theorem edge_dual (side : Dir) (b : Bar P) :
    edge side.flip (dualBar b) = OrderDual.toDual (edge side b) := by
  cases side <;> rfl

private theorem dualCenter_core (z : Center P) :
    z.dual.core = dualBar z.core := by
  apply bar_eq
  · simp only [Center.dual, Center.core, Center.seedBounds, dualBar, dualSeg, ← toDual_min, ← toDual_max]
  · simp only [Center.dual, Center.core, Center.seedBounds, dualBar, dualSeg, ← toDual_min, ← toDual_max]

private theorem dualCenter_stop (z : Center P) : z.dual.stop = z.stop := by
  simp [Center.stop, Center.cover, Center.dual]

private theorem dualCenter_extendsWith (z : Center P) (s : Seg P) :
    z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by
  unfold Center.extendsWith overlaps
  rw [dualCenter_core]
  simp only [dualBar, dualSeg, ← toDual_min, ← toDual_max, OrderDual.toDual_le_toDual]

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
      simp only [Option.map_some, dualCenter_stop]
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
private theorem dualCenter_zSegs (z : Center P) :
    z.dual.zSegs = z.zSegs.map dualSeg := by
  unfold Center.zSegs Center.cover Center.dual
  rw [show (dualSeg z.a :: dualSeg z.b :: dualSeg z.c :: z.more.map dualSeg) =
      (z.a :: z.b :: z.c :: z.more).map dualSeg by rfl]
  rw [List.filter_map]
  have hf : ((fun s : Seg (OrderDual P) => decide (s.dir = (dualSeg z.a).dir)) ∘ dualSeg) =
      (fun s : Seg P => decide (s.dir = z.a.dir)) := by
    funext s
    simp only [Function.comp_apply, dualSeg]
    exact decide_eq_of_iff ⟨dir_flip_inj, congrArg Dir.flip⟩
  exact congrArg (fun f => List.map dualSeg (List.filter f (z.a :: z.b :: z.c :: z.more))) hf

private def dualCoreHull (c : CoreHull P) : CoreHull (OrderDual P) :=
  ⟨dualBar c.core, dualBar c.hull,
   OrderDual.toDual_le_toDual.mpr c.inside.2, OrderDual.toDual_le_toDual.mpr c.inside.1⟩

private def hullStep {A : Type u} [LinearOrder A] (x : CoreHull A) (s : Seg A) : CoreHull A :=
  ⟨x.core, ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
    le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
    le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩

private theorem coreHull_eq {A : Type u} [LinearOrder A] {x y : CoreHull A}
    (hc : x.core = y.core) (hh : x.hull = y.hull) : x = y := by
  cases x; cases y; simp only at hc hh; subst hc; subst hh; rfl

private theorem hullStep_dual (acc : CoreHull P) (s : Seg P) :
    hullStep (dualCoreHull acc) (dualSeg s) = dualCoreHull (hullStep acc s) := by
  apply coreHull_eq rfl
  apply bar_eq
  · simp only [hullStep, dualCoreHull, dualBar, dualSeg, ← toDual_min, ← toDual_max]
  · simp only [hullStep, dualCoreHull, dualBar, dualSeg, ← toDual_min, ← toDual_max]

private theorem foldl_dualBar (acc : CoreHull P) (xs : List (Seg P)) :
    ((xs.map dualSeg).foldl hullStep (dualCoreHull acc)).hull = dualBar (xs.foldl hullStep acc).hull := by
  induction xs generalizing acc with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.foldl_cons, hullStep_dual]
    exact ih (hullStep acc s)

private theorem dualCenter_zZone_hull (z : Center P) :
    z.dual.zZone.hull = dualBar z.zZone.hull := by
  change (z.dual.zSegs.foldl hullStep ⟨z.dual.core, z.dual.core, le_refl _, le_refl _⟩).hull =
    dualBar (z.zSegs.foldl hullStep ⟨z.core, z.core, le_refl _, le_refl _⟩).hull
  rw [dualCenter_zSegs]
  have hinit : (⟨z.dual.core, z.dual.core, le_refl _, le_refl _⟩ : CoreHull (OrderDual P)) =
      dualCoreHull ⟨z.core, z.core, le_refl _, le_refl _⟩ :=
    coreHull_eq (dualCenter_core z) (dualCenter_core z)
  rw [hinit]
  exact foldl_dualBar ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs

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

end Helpers
variable {P : Type} [LinearOrder P]
theorem c9Mirror
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k)
    (side : Dir) (cut : Nat) :
    c9 d' jD side.flip cut = c9 d jP side cut := by
  unfold c9
  dsimp only
  rw [h.originEq, dualDecomp_phaseAt h]
  congr 1
  apply any_eq_of_map_eq d'.ledger.completed d.ledger.completed
    (fun b => (b.first, b.stop, b.centers))
    (fun b => (b.first, b.stop, b.centers.map Center.dual)) _ _ h.completedEq
  intro b' b hbb
  simp only [Prod.mk.injEq] at hbb
  obtain ⟨_, hstop, hcs⟩ := hbb
  have htr : (classifyTrend b' = some (match side.flip with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) ↔
      (classifyTrend b = some (match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) := by
    rw [classifyTrend_dual b b' hcs]
    cases hct : classifyTrend b with
    | none => cases side <;> simp [Dir.flip]
    | some v => cases v <;> cases side <;> simp [TrendKind.dual, Dir.flip]
  have hstop_iff : b'.stop = cut ↔ b.stop = cut := by rw [hstop]
  congr 1
  · cases side <;> exact decide_eq_of_iff (and_congr hstop_iff (by simpa [Dir.flip] using htr))
  rw [hcs, ← List.map_reverse, readClose_mirror d d' h (cut - 1), dualDecomp_prices? h (cut - 1)]
  cases b.centers.reverse with
  | nil => rfl
  | cons z rest =>
    cases rest with
    | nil => rfl
    | cons prev rest2 =>
      cases readClose d (cut - 1) with
      | none => rfl
      | some closing =>
        cases d.prices? (cut - 1) with
        | none => rfl
        | some pr =>
          rcases pr with ⟨en, ex⟩
          simp only [List.map_cons, Option.map_some, dualCenter_stop]
          have hcl : (closing.flip = side.flip.flip) ↔ (closing = side.flip) :=
            ⟨dir_flip_inj, congrArg Dir.flip⟩
          have hexit : firstExit z.dual side.flip.flip (OrderDual.toDual ex) = firstExit z side.flip ex := by
            unfold firstExit
            rw [dualCenter_core, edge_dual, ahead_dual]
          have hcond : decide (z.stop < cut ∧ prev.stop < z.dual.start ∧ closing.flip = side.flip.flip) =
              decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) :=
            decide_eq_of_iff (and_congr Iff.rfl (and_congr Iff.rfl hcl))
          change (decide (z.stop < cut ∧ prev.stop < z.dual.start ∧ closing.flip = side.flip.flip) &&
              firstExit z.dual side.flip.flip (OrderDual.toDual ex) &&
              decide (net d' prev.stop z.dual.start = some closing.flip) &&
              (List.range (z.dual.start - prev.stop)).any fun n =>
                Option.any (fun _ => jD d' z.dual (prev.stop + n) (cut - 1)) d'.steps[prev.stop + n]?) = _
          have hn : decide (net d' prev.stop z.dual.start = some closing.flip) =
              decide (net d prev.stop z.start = some closing) := by
            rw [More.netMirror h prev.stop z.dual.start]
            exact decide_eq_of_iff (option_map_eq_some_iff_flip _ _)
          rw [hcond, hexit, hn]
          congr 1
          apply congrArg (List.any (List.range (z.start - prev.stop)))
          funext n
          rw [h.stepsEq, List.getElem?_map]
          cases d.steps[prev.stop + n]? with
          | none => rfl
          | some _ => simp only [Option.map_some, Option.any_some, hj]
#print axioms c9Mirror
end Audit2555.Mirror9
