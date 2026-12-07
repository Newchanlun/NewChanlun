import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.SameLevelSearchLead
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.NoCap
import Chan.Defs.Level.Canonical
import Chan.Defs.Alt.Zigzag
import Chan.Defs.Base.Segment
import Chan.Proofs.RealEndpoints
import Research2555.Defs

namespace Research2555.Structure

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Base
open Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.RealEndpoints
open Research2555

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

universe u

/-! ### 1. 镜像等变（OrderDual 对偶） -/

section MirrorEquivariance

variable {P : Type u} [LinearOrder P]

/-- 两个分解（原序与对偶序）满足结构镜像对应关系。 -/
structure IsDualDecomp (d : Decomposition P) (d' : Decomposition (OrderDual P)) : Prop where
  depthEq : d'.depth = d.depth
  stepsEq : d'.steps = d.steps.map dualSeg
  marksEq : d'.marks = d.marks
  originEq : d'.origin = d.origin
  centersEq : d'.ledger.centers = d.ledger.centers.map Center.dual
  completedEq : d'.ledger.completed.map (fun b => (b.first, b.stop, b.centers)) =
    d.ledger.completed.map (fun b => (b.first, b.stop, b.centers.map Center.dual))
  closingEq : ∀ i, d'.closingDir? i = (d.closingDir? i).map Dir.flip

/-- 方向读取器的镜像等变性。 -/
def ReaderMirrorEquiv (rP : DirReader P) (rD : DirReader (OrderDual P)) : Prop :=
  ∀ (d : Decomposition P) (d' : Decomposition (OrderDual P)),
    IsDualDecomp d d' → ∀ i, rD d' i = (rP d i).map Dir.flip

theorem dir_flip_flip (x : Dir) : x.flip.flip = x := by cases x <;> rfl

theorem dir_flip_inj {x y : Dir} (h : x.flip = y.flip) : x = y := by
  cases x <;> cases y <;> simp_all [Dir.flip]

theorem readOpen_mirror : ReaderMirrorEquiv (readOpen (P := P)) (readOpen (P := OrderDual P)) := by
  intro d d' h i
  unfold readOpen
  rw [h.stepsEq, List.getElem?_map]
  cases d.steps[i]? with
  | none => rfl
  | some s => rfl

theorem readClose_mirror : ReaderMirrorEquiv (readClose (P := P)) (readClose (P := OrderDual P)) := by
  intro d d' h i
  exact h.closingEq i

theorem readPrice_mirror : ReaderMirrorEquiv (readPrice (P := P)) (readPrice (P := OrderDual P)) := by
  intro d d' h i
  unfold readPrice
  rw [h.stepsEq, List.getElem?_map]
  cases d.steps[i]? with
  | none => rfl
  | some s =>
    simp only [Option.map_some, Option.bind_some]
    exact priceDir?_dualSeg s

private theorem option_map_eq_some_iff_flip (o : Option Dir) (x : Dir) :
    o.map Dir.flip = some x.flip ↔ o = some x := by
  cases o with
  | none => simp
  | some y =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨dir_flip_inj, congrArg Dir.flip⟩

theorem readOpenClose_mirror :
    ReaderMirrorEquiv (readOpenClose (P := P)) (readOpenClose (P := OrderDual P)) := by
  intro d d' h i
  unfold readOpenClose
  rw [readOpen_mirror d d' h i, readClose_mirror d d' h i]
  cases readOpen d i with
  | none => simp
  | some a =>
    cases readClose d i with
    | none => simp
    | some b => cases a <;> cases b <;> rfl

theorem readOpenPrice_mirror :
    ReaderMirrorEquiv (readOpenPrice (P := P)) (readOpenPrice (P := OrderDual P)) := by
  intro d d' h i
  unfold readOpenPrice
  rw [readOpen_mirror d d' h i, readPrice_mirror d d' h i]
  cases readOpen d i with
  | none => simp
  | some a =>
    cases readPrice d i with
    | none => simp
    | some c => cases a <;> cases c <;> rfl

theorem readClosePrice_mirror :
    ReaderMirrorEquiv (readClosePrice (P := P)) (readClosePrice (P := OrderDual P)) := by
  intro d d' h i
  unfold readClosePrice
  rw [readClose_mirror d d' h i, readPrice_mirror d d' h i]
  cases readClose d i with
  | none => simp
  | some b =>
    cases readPrice d i with
    | none => simp
    | some c => cases b <;> cases c <;> rfl

theorem readAllThree_mirror :
    ReaderMirrorEquiv (readAllThree (P := P)) (readAllThree (P := OrderDual P)) := by
  intro d d' h i
  unfold readAllThree
  rw [readOpen_mirror d d' h i, readClose_mirror d d' h i, readPrice_mirror d d' h i]
  cases readOpen d i with
  | none => simp
  | some a =>
    cases readClose d i with
    | none => simp
    | some b =>
      cases readPrice d i with
      | none => simp
      | some c => cases a <;> cases b <;> cases c <;> rfl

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

/-- 任意镜像等变读取器下，中枢震荡买卖点 `oscillationPointWith` 严格镜像等变。 -/
theorem oscillationPointWith_mirror {rP : DirReader P} {rD : DirReader (OrderDual P)}
    (hr : ReaderMirrorEquiv rP rD)
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    (side : Dir) (cut : Nat) :
    oscillationPointWith rD d' side.flip cut = oscillationPointWith rP d side cut := by
  unfold oscillationPointWith
  rw [dualDecomp_phaseAt h, h.originEq, dualDecomp_recent h, h.stepsEq, List.getElem?_map,
      dualDecomp_prices? h]
  congr 1
  cases d.recent d.origin cut with
  | none => rfl
  | some z =>
    cases d.steps[cut - 1]? with
    | none => rfl
    | some a =>
      cases d.prices? (cut - 1) with
      | none => rfl
      | some pr =>
        rcases pr with ⟨en, ex⟩
        simp only [Option.map_some]
        have hdir : (rD d' (cut - 1) = some side.flip.flip) ↔ (rP d (cut - 1) = some side.flip) := by
          rw [hr d d' h (cut - 1)]
          exact option_map_eq_some_iff_flip (rP d (cut - 1)) side.flip
        have hext : z.dual.extendsWith (dualSeg a) ↔ z.extendsWith a := dualCenter_extendsWith z a
        have hedge : edge side.flip.flip z.dual.core = OrderDual.toDual (edge side.flip z.core) := by
          rw [dualCenter_core, dir_flip_flip]
          cases side <;> rfl
        have hahead : ahead side.flip (OrderDual.toDual ex) (edge side.flip.flip z.dual.core) =
            ahead side ex (edge side.flip z.core) := by
          rw [hedge, ahead_dual]
        rw [hahead]
        congr 1
        exact decide_eq_of_iff (and_congr hdir hext)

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

/-- 任意镜像等变读取器与镜像等变力度判定下，一类买卖点 `firstPointWith` 严格镜像等变。 -/
theorem firstPointWith_mirror
    {rLP rCP : DirReader P} {rLD rCD : DirReader (OrderDual P)}
    (hrL : ReaderMirrorEquiv rLP rLD) (hrC : ReaderMirrorEquiv rCP rCD)
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k)
    (side : Dir) (cut : Nat) :
    firstPointWith rLD rCD d' jD side.flip cut = firstPointWith rLP rCP d jP side cut := by
  unfold firstPointWith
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
  have hhead : decide (b'.stop = cut ∧ classifyTrend b' = some (match side.flip with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) =
      decide (b.stop = cut ∧ classifyTrend b = some (match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) := by
    cases side <;> exact decide_eq_of_iff (and_congr hstop_iff (by simpa [Dir.flip] using htr))
  rw [hhead]
  congr 1
  rw [hcs, ← List.map_reverse, hrL d d' h (cut - 1), dualDecomp_prices? h (cut - 1)]
  cases b.centers.reverse with
  | nil => rfl
  | cons z rest =>
    cases rest with
    | nil => rfl
    | cons prev rest2 =>
      cases rLP d (cut - 1) with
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
              (List.range (z.dual.start - prev.stop)).any fun n =>
                Option.any (fun _ => decide (rCD d' (prev.stop + n) = some closing.flip) && jD d' z.dual (prev.stop + n) (cut - 1))
                  d'.steps[prev.stop + n]?) = _
          rw [hcond, hexit]
          congr 1
          apply congrArg (List.any (List.range (z.start - prev.stop)))
          funext n
          rw [h.stepsEq, List.getElem?_map]
          cases d.steps[prev.stop + n]? with
          | none => rfl
          | some _ =>
            simp only [Option.map_some, Option.any_some]
            rw [hrC d d' h (prev.stop + n), hj z (prev.stop + n) (cut - 1)]
            congr 1
            exact decide_eq_of_iff (option_map_eq_some_iff_flip (rCP d (prev.stop + n)) closing)

/-- 候选 C8（连接段不筛方向）在任意镜像等变 `readLeave` 与 `judge` 下同样严格镜像等变。 -/
theorem firstPointNoConnDir_mirror
    {rLP : DirReader P} {rLD : DirReader (OrderDual P)}
    (hrL : ReaderMirrorEquiv rLP rLD)
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k)
    (side : Dir) (cut : Nat) :
    firstPointNoConnDir rLD d' jD side.flip cut = firstPointNoConnDir rLP d jP side cut := by
  unfold firstPointNoConnDir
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
  have hhead : decide (b'.stop = cut ∧ classifyTrend b' = some (match side.flip with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) =
      decide (b.stop = cut ∧ classifyTrend b = some (match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) := by
    cases side <;> exact decide_eq_of_iff (and_congr hstop_iff (by simpa [Dir.flip] using htr))
  rw [hhead]
  congr 1
  rw [hcs, ← List.map_reverse, hrL d d' h (cut - 1), dualDecomp_prices? h (cut - 1)]
  cases b.centers.reverse with
  | nil => rfl
  | cons z rest =>
    cases rest with
    | nil => rfl
    | cons prev rest2 =>
      cases rLP d (cut - 1) with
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
              (List.range (z.dual.start - prev.stop)).any fun n =>
                Option.any (fun _ => jD d' z.dual (prev.stop + n) (cut - 1)) d'.steps[prev.stop + n]?) = _
          rw [hcond, hexit]
          congr 1
          apply congrArg (List.any (List.range (z.start - prev.stop)))
          funext n
          rw [h.stepsEq, List.getElem?_map]
          cases d.steps[prev.stop + n]? with
          | none => rfl
          | some _ => simp only [Option.map_some, Option.any_some, hj]

/-- 镜像反例（淘汰平端偏多 `readPriceBiasUp`）：在平端段 `entry = exit = 10` 上，原序与对偶序均返回 `some .up`，破坏镜像等变。 -/
def flatSeg : Seg Int := ⟨.up, ⟨5, 15, by decide⟩, ⟨0, 0, le_rfl⟩, 10, 10, by decide, by decide⟩

theorem readPriceBiasUp_not_mirror :
    (if flatSeg.exit < flatSeg.entry then Dir.down else Dir.up) = .up ∧
    (if (dualSeg flatSeg).exit < (dualSeg flatSeg).entry then Dir.down else Dir.up) = .up ∧
    Dir.up ≠ Dir.up.flip := by decide

end MirrorEquivariance

/-! ### 2. 深度 0 与主干现行读法的关系 -/

section DepthZero

variable {P : Type u} [LinearOrder P]

/-- 深度 0 上，收笔方向恒等于起笔方向（直接来自 `Decomposition.closingAtBase`）。 -/
theorem depth0_close_eq_open (d : Decomposition P) (h0 : d.depth = 0) (i : Nat) :
    readClose d i = readOpen d i :=
  d.closingAtBase h0 i

/-- 深度 0 上，起收一致读法恒等于起笔方向。 -/
theorem depth0_openClose_eq_open (d : Decomposition P) (h0 : d.depth = 0) (i : Nat) :
    readOpenClose d i = readOpen d i := by
  unfold readOpenClose
  rw [depth0_close_eq_open d h0 i]
  cases readOpen d i with
  | none => rfl
  | some a => simp

/-- 单段净价格方向等于起笔方向的精确充要条件：起笔向上时 `entry < exit`，向下时 `exit < entry`。 -/
theorem seg_priceDir?_eq_open_iff (s : Seg P) :
    s.priceDir? = some s.dir ↔
      (s.dir = .up → s.entry < s.exit) ∧ (s.dir = .down → s.exit < s.entry) := by
  unfold Seg.priceDir?
  cases hd : s.dir with
  | up =>
    constructor
    · intro h
      refine ⟨fun _ => ?_, fun hc => nomatch hc⟩
      by_cases h1 : s.entry < s.exit
      · exact h1
      · by_cases h2 : s.exit < s.entry <;> simp [h1, h2] at h
    · intro h
      have h1 : s.entry < s.exit := h.1 rfl
      simp [h1]
  | down =>
    constructor
    · intro h
      refine ⟨(fun hc => nomatch hc), fun _ => ?_⟩
      by_cases h1 : s.entry < s.exit
      · simp [h1] at h
      · by_cases h2 : s.exit < s.entry
        · exact h2
        · simp [h1, h2] at h
    · intro h
      have h2 : s.exit < s.entry := h.2 rfl
      have h1 : ¬ s.entry < s.exit := not_lt_of_gt h2
      simp [h1, h2]

/-- 由主干线段 `Segment P` 转换而来的基底段自动满足净价格方向等于起笔方向（由 `Segment.forward` 保证）。 -/
theorem segment_toSeg_priceDir? (s : Segment P) :
    s.toSeg.priceDir? = some s.toSeg.dir := by
  apply (seg_priceDir?_eq_open_iff s.toSeg).mpr
  have hf := s.forward
  unfold advances at hf
  unfold Segment.toSeg
  dsimp only
  cases hd : s.a.dir with
  | up =>
    simp [hd] at hf
    exact ⟨fun _ => hf, (fun hc => nomatch hc)⟩
  | down =>
    simp [hd] at hf
    exact ⟨(fun hc => nomatch hc), fun _ => hf⟩

/-- 深度 0 上，若所有段满足净价格方向与起笔方向一致，则 C1 至 C7 全部读取器逐点相等。 -/
theorem depth0_all_seven_agree_of_aligned (d : Decomposition P) (h0 : d.depth = 0)
    (halign : ∀ s ∈ d.steps, s.priceDir? = some s.dir) (i : Nat) :
    readClose d i = readOpen d i ∧
    readPrice d i = readOpen d i ∧
    readOpenClose d i = readOpen d i ∧
    readOpenPrice d i = readOpen d i ∧
    readClosePrice d i = readOpen d i ∧
    readAllThree d i = readOpen d i := by
  have hc : readClose d i = readOpen d i := depth0_close_eq_open d h0 i
  have hp : readPrice d i = readOpen d i := by
    unfold readPrice readOpen
    cases hget : d.steps[i]? with
    | none => rfl
    | some s =>
      have hmem : s ∈ d.steps := List.mem_of_getElem? hget
      simp [halign s hmem]
  refine ⟨hc, hp, ?_, ?_, ?_, ?_⟩
  · unfold readOpenClose; rw [hc]; cases readOpen d i <;> simp
  · unfold readOpenPrice; rw [hp]; cases readOpen d i <;> simp
  · unfold readClosePrice; rw [hc, hp]; cases readOpen d i <;> simp
  · unfold readAllThree; rw [hc, hp]; cases readOpen d i <;> simp

/-- 深度 0 反例：即便 `depth = 0`，平端段（`entry = exit`）使 `readPrice = none ≠ readOpen = readClose`，并翻转 `oscillationPoint`。 -/
def d0FlatSteps : List (Seg Int) :=
  [ ⟨.up, ⟨0, 10, by decide⟩, ⟨0, 0, le_rfl⟩, 0, 10, by decide, by decide⟩,
    ⟨.down, ⟨0, 10, by decide⟩, ⟨1, 1, le_rfl⟩, 10, 0, by decide, by decide⟩,
    ⟨.down, ⟨0, 10, by decide⟩, ⟨2, 2, le_rfl⟩, 0, 0, by decide, by decide⟩ ]

def d0FlatZ : Center Int := (Center.window? d0FlatSteps 0 3).get (by decide)

def d0FlatLed : StageLedger (sameLevelRule 0 noCapRule) 0 d0FlatSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg d0FlatSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [d0FlatZ]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide

def d0FlatDecomp : Decomposition Int :=
  ⟨0, sameLevelRule 0 noCapRule, d0FlatSteps, [0], d0FlatLed,
    fun i => d0FlatSteps[i]?.map Seg.dir, by intro _ _; rfl⟩

theorem depth0_flat_price_ne_open :
    d0FlatDecomp.depth = 0 ∧
    readOpen d0FlatDecomp 2 = some .down ∧
    readClose d0FlatDecomp 2 = some .down ∧
    readPrice d0FlatDecomp 2 = none ∧
    oscillationPoint_open d0FlatDecomp .up 3 = true ∧
    oscillationPoint_close d0FlatDecomp .up 3 = true ∧
    oscillationPoint_price d0FlatDecomp .up 3 = false := by decide

end DepthZero

/-! ### 3. 塔上两两一致域、奇偶充要定理、接缝交替律与奇数块净价反例 -/

section TowerAgreement

variable {P : Type u} [LinearOrder P]

private theorem altSeq_dir_period (base : AltSeq P) (i n : Nat) (h : i + n < base.items.length) :
    (base.items[i + n]'h).dir =
      if n % 2 = 0 then (base.items[i]'(by omega)).dir else (base.items[i]'(by omega)).dir.flip := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : i + n < base.items.length := by omega
    have hch := List.isChain_iff_getElem.mp base.alternating (i + n) h
    have hch' : (base.items[i + n]'hn).dir ≠ (base.items[i + (n + 1)]'h).dir := by
      simpa only [Nat.add_assoc] using hch
    have he : (base.items[i + (n + 1)]'h).dir = (base.items[i + n]'hn).dir.flip := by
      cases ha : (base.items[i + n]'hn).dir <;> cases hb : (base.items[i + (n + 1)]'h).dir
      · rw [ha, hb] at hch'; exact absurd rfl hch'
      · rfl
      · rfl
      · rw [ha, hb] at hch'; exact absurd rfl hch'
    rw [he, ih hn]
    by_cases hp : n % 2 = 0
    · have hs : (n + 1) % 2 ≠ 0 := by omega
      simp [hp, hs]
    · have hs : (n + 1) % 2 = 0 := by omega
      simp [hp, hs, dir_flip_flip]

/-- 某层段表与底层切点及起笔方向完全对齐的辅助谓词。 -/
private def StageDirAligned (base : AltSeq P) (st : Stage P) : Prop :=
  ∃ hal : StageEndpointsAligned base st,
    ∀ (k : Nat) (hk : k < st.items.length),
      ∃ (h0 : st.raw[k]'(by obtain ⟨hlen, _⟩ := hal; omega) < base.items.length),
        st.items[k].dir = (base.items[st.raw[k]'(by obtain ⟨hlen, _⟩ := hal; omega)]'h0).dir

private theorem mapM_coarsen_len_get {xs ys : List (Seg P)} {pairs : List (Nat × Nat)}
    (hm : pairs.mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys) :
    ∃ hlen : ys.length = pairs.length,
      ∀ (k : Nat) (hk : k < pairs.length),
        BlockRule.coarsen xs pairs[k].1 pairs[k].2 .firstSegment = some (ys[k]'(by omega)) := by
  induction pairs generalizing ys with
  | nil => simp at hm; subst ys; exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hc : BlockRule.coarsen xs p.1 p.2 .firstSegment with
    | none => simp [hc] at hm
    | some u =>
      rw [hc] at hm
      cases hr : ps.mapM (fun q => BlockRule.coarsen xs q.1 q.2 .firstSegment) with
      | none => simp [hr] at hm
      | some us =>
        rw [hr] at hm; simp only [pure, Option.some.injEq] at hm; subst ys
        obtain ⟨hl, hg⟩ := ih hr
        refine ⟨by simp [hl], fun k hk => ?_⟩
        cases k with
        | zero => exact hc
        | succ k' => exact hg k' (by simp at hk; omega)

private theorem stage_ascend_dir_aligned {base : AltSeq P} {st up : Stage P} {marks localCuts : List Nat}
    (hda : StageDirAligned base st)
    (hasc : st.ascend .firstSegment marks = some (localCuts, up)) :
    StageDirAligned base up := by
  obtain ⟨hal, hdir⟩ := hda
  have hup_al := stage_ascend_aligned hal hasc
  refine ⟨hup_al, ?_⟩
  obtain ⟨hst_len, hst_pw, hst_bnd, _⟩ := hal
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hok
    have hsub : ∀ m ∈ marks, m ∈ st.raw := fun m hm => by
      simpa using List.all_eq_true.mp hok.2 m hm
    simp only [bind, Option.bind] at hasc
    set lc := marks.map (fun j => st.raw.idxOf j)
    cases hm : (lc.zip lc.tail).mapM (fun p => BlockRule.coarsen st.items p.1 p.2 .firstSegment) with
    | none => simp [hm] at hasc
    | some ys =>
      rw [hm] at hasc
      simp only [Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨_, hup⟩ := hasc
      subst up
      obtain ⟨hylen, hget_coarsen⟩ := mapM_coarsen_len_get hm
      intro k hk
      change k < ys.length at hk
      have hkp : k < (lc.zip lc.tail).length := by omega
      have hck := hget_coarsen k hkp
      have hlc_len : lc.length = marks.length := List.length_map _
      have hpair_len : (lc.zip lc.tail).length = marks.length - 1 := by
        simp [List.length_zip, List.length_tail, hlc_len]
      have hk1 : k + 1 < lc.length := by omega
      have hpair_k : (lc.zip lc.tail)[k]'hkp = (lc[k]'(by omega), lc[k + 1]'hk1) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [hpair_k] at hck
      obtain ⟨hi_st, _, _, _, _, _, hd_u⟩ := coarsen_first_endpoints hck
      set i0 := lc[k]'(by omega)
      have hk_marks : k < marks.length := by
        have : marks.length = ys.length + 1 := hup_al.1
        omega
      have hraw_i0 : st.raw[i0]'(by omega) = marks[k]'hk_marks := by
        simp only [i0, lc, List.getElem_map]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hk_marks)))
      obtain ⟨hb0, hst_d⟩ := hdir i0 hi_st
      refine ⟨hraw_i0 ▸ hb0, ?_⟩
      change ys[k].dir = _
      rw [hd_u]
      change (st.items[i0]'hi_st).dir = _
      rw [hst_d]
      simp only [hraw_i0]

private theorem realize_len_eq {st top : Stage P} {cuts : List (List Nat)}
    {levels : List (Stage P × List Nat)}
    (hreal : realize .firstSegment st cuts = some (levels, top)) :
    levels.length = cuts.length := by
  induction cuts generalizing st levels with
  | nil => simp [realize] at hreal; obtain ⟨rfl, _⟩ := hreal; rfl
  | cons row rows ih =>
    unfold realize at hreal
    cases ha : st.ascend .firstSegment row with
    | none => simp [ha] at hreal
    | some p =>
      simp only [ha, bind, Option.bind] at hreal
      cases hr : realize .firstSegment p.2 rows with
      | none => simp [hr] at hreal
      | some q =>
        obtain ⟨q1, q2⟩ := q
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        simp [ih hr]

private theorem ascend_raw_eq {st up : Stage P} {row localCuts : List Nat}
    (ha : st.ascend .firstSegment row = some (localCuts, up)) :
    up.raw = row := by
  unfold Stage.ascend at ha
  split at ha
  · contradiction
  · set lc := row.map (fun j => st.raw.idxOf j)
    cases hm : (lc.zip lc.tail).mapM (fun p => BlockRule.coarsen st.items p.1 p.2 .firstSegment) with
    | none => simp [lc, hm] at ha
    | some ys =>
      simp only [lc, hm, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at ha
      exact (congrArg Stage.raw ha.2).symm

private theorem realize_dir_aligned {base : AltSeq P} {st top : Stage P} {cuts : List (List Nat)}
    {levels : List (Stage P × List Nat)}
    (hda : StageDirAligned base st)
    (hreal : realize .firstSegment st cuts = some (levels, top)) :
    (∀ (n : Nat) (hn : n < levels.length),
      StageDirAligned base levels[n].1 ∧
      (∀ (hpos : 0 < n), levels[n].1.raw = cuts[n - 1]'(by have := realize_len_eq hreal; omega))) ∧
    StageDirAligned base top ∧
    (∀ (hpos : 0 < cuts.length), top.raw = cuts[cuts.length - 1]'(by omega)) := by
  induction cuts generalizing st levels with
  | nil =>
    simp [realize] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨fun n hn => by simp at hn, hda, fun h => by simp at h⟩
  | cons row rows ih =>
    unfold realize at hreal
    cases ha : st.ascend .firstSegment row with
    | none => simp [ha] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      simp only [ha, bind, Option.bind] at hreal
      cases hr : realize .firstSegment up rows with
      | none => simp [hr] at hreal
      | some q =>
        obtain ⟨more, last⟩ := q
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hup_raw : up.raw = row := ascend_raw_eq ha
        obtain ⟨hmore, htop_da, htop_raw⟩ := ih (stage_ascend_dir_aligned hda ha) hr
        refine ⟨?_, htop_da, ?_⟩
        · intro n hn
          cases n with
          | zero => exact ⟨hda, fun h => by omega⟩
          | succ m =>
            have hm : m < more.length := by simp at hn; omega
            obtain ⟨hdam, hrawm⟩ := hmore m hm
            refine ⟨hdam, ?_⟩
            intro _
            cases m with
            | zero =>
              cases rows with
              | nil => simp [realize] at hr; obtain ⟨rfl, _⟩ := hr; simp at hm
              | cons r2 rs2 =>
                unfold realize at hr
                cases ha2 : up.ascend .firstSegment r2 with
                | none => simp [ha2] at hr
                | some p2 =>
                  simp only [ha2, bind, Option.bind] at hr
                  cases hr2 : realize .firstSegment p2.2 rs2 with
                  | none => simp [hr2] at hr
                  | some q2 =>
                    simp only [hr2, Option.some.injEq, Prod.mk.injEq] at hr
                    obtain ⟨rfl, _⟩ := hr
                    exact hup_raw
            | succ m' =>
              exact hrawm (by omega)
        · intro _
          cases rows with
          | nil =>
            simp [realize] at hr
            obtain ⟨_, rfl⟩ := hr
            exact hup_raw
          | cons r2 rs2 =>
            exact htop_raw (by simp)

/-- 塔上任意正深度 `depth = n + 1` 的分解，给出第 `i` 段的起笔方向、收笔方向与底层块起止边界 `[r0, r1)` 的精确刻画：
1. 起笔方向等于底层块首段方向；
2. 收笔方向等于底层块末段方向；
3. **起笔与收笔一致当且仅当该块所含底层段数 `r1 - r0` 为奇数**。 -/
theorem tower_open_close_iff_odd {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    {i : Nat} (hi : i < d.steps.length) :
    ∃ (row : List Nat) (hrow : t.cuts[n]? = some row)
      (hri : i < row.length) (hri1 : i + 1 < row.length)
      (h0 : row[i]'hri < base.items.length)
      (h1 : row[i + 1]'hri1 - 1 < base.items.length),
      row[i]'hri < row[i + 1]'hri1 ∧
      readOpen d i = some (base.items[row[i]'hri]'h0).dir ∧
      readClose d i = some (base.items[row[i + 1]'hri1 - 1]'h1).dir ∧
      (readOpen d i = readClose d i ↔ (row[i + 1]'hri1 - row[i]'hri) % 2 = 1) := by
  unfold Decomposition.ofTowerStage? at hext
  split at hext
  · contradiction
  · rename_i levels top hs
    split at hext
    · contradiction
    · rename_i stage marks hst
      split at hext
      · contradiction
      · rename_i led hcert
        cases hext
        have hbot_da : StageDirAligned base (Stage.bottom base) := by
          refine ⟨⟨by simp [Stage.bottom], by simp [Stage.bottom, List.pairwise_lt_range],
            fun r hr => by simp [Stage.bottom] at hr; omega,
            fun k hk => ⟨by simp [Stage.bottom]; exact hk, by simp [Stage.bottom]; exact hk,
              by simp [Stage.bottom], by simp [Stage.bottom], by simp [Stage.bottom]⟩⟩,
            fun k hk => ⟨by simp [Stage.bottom]; exact hk, by simp [Stage.bottom]⟩⟩
        obtain ⟨hlev, htop_da, htop_raw⟩ := realize_dir_aligned hbot_da hs
        have hlen_cuts : levels.length = t.cuts.length := realize_len_eq hs
        have hstage_info : StageDirAligned base stage ∧
            ∃ (hn_lt : n < t.cuts.length), stage.raw = t.cuts[n]'hn_lt := by
          by_cases htop_eq : n + 1 = levels.length
          · simp only [htop_eq, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            have hpos : 0 < t.cuts.length := by omega
            refine ⟨htop_da, by omega, ?_⟩
            have hidx : t.cuts.length - 1 = n := by omega
            simpa only [hidx] using htop_raw hpos
          · have hneq : (n + 1 == levels.length) = false := beq_false_of_ne htop_eq
            simp only [hneq] at hst
            have hn1 : n + 1 < levels.length := (List.getElem?_eq_some_iff.mp hst).1
            have hget := (List.getElem?_eq_some_iff.mp hst).2
            obtain ⟨hdn, hrawn⟩ := hlev (n + 1) hn1
            have hst_eq : stage = levels[n + 1].1 := (congrArg Prod.fst hget).symm
            subst hst_eq
            exact ⟨hdn, by omega, hrawn (by omega)⟩
        obtain ⟨⟨hal_s, hdir_s⟩, hn_lt, hraw_eq⟩ := hstage_info
        obtain ⟨hlen_s, hpw_s, hbnd_s, hal_k⟩ := hal_s
        change i < stage.items.length at hi
        have hlen_row : (t.cuts[n]'hn_lt).length = stage.items.length + 1 := by
          rw [← hraw_eq]; exact hlen_s
        have hri : i < (t.cuts[n]'hn_lt).length := by omega
        have hri1 : i + 1 < (t.cuts[n]'hn_lt).length := by omega
        obtain ⟨h0_s, h1_s, hlt_s, _, _⟩ := hal_k i hi
        obtain ⟨h0_d, hdir_i⟩ := hdir_s i hi
        have h0 : (t.cuts[n]'hn_lt)[i]'hri < base.items.length := by simpa [hraw_eq] using h0_s
        have h1 : (t.cuts[n]'hn_lt)[i + 1]'hri1 - 1 < base.items.length := by simpa [hraw_eq] using h1_s
        have hlt : (t.cuts[n]'hn_lt)[i]'hri < (t.cuts[n]'hn_lt)[i + 1]'hri1 := by simpa [hraw_eq] using hlt_s
        have hopen : readOpen ⟨n + 1, r, stage.items, marks, led, t.closingDir? (n + 1), fun h => nomatch h⟩ i =
            some (base.items[(t.cuts[n]'hn_lt)[i]'hri]'h0).dir := by
          unfold readOpen
          dsimp only
          rw [List.getElem?_eq_getElem hi]
          simp only [Option.map_some, Option.some.injEq]
          rw [hdir_i]
          exact congrArg (fun idx => (base.items[idx]'(by omega)).dir) (by simpa [hraw_eq])
        have hclose : readClose ⟨n + 1, r, stage.items, marks, led, t.closingDir? (n + 1), fun h => nomatch h⟩ i =
            some (base.items[(t.cuts[n]'hn_lt)[i + 1]'hri1 - 1]'h1).dir := by
          unfold readClose LevelTower.closingDir?
          dsimp only
          rw [List.getElem?_eq_getElem hn_lt]
          simp only [bind, Option.bind]
          rw [List.getElem?_eq_getElem hri1]
          simp only [bind, Option.bind]
          unfold closingDirBefore?
          cases hval : (t.cuts[n]'hn_lt)[i + 1]'hri1 with
          | zero => omega
          | succ m =>
            rw [List.getElem?_eq_getElem (by omega : m < base.items.length)]
            simp only [Option.map_some, Option.some.injEq]
            exact congrArg (fun idx => (base.items[idx]'(by omega)).dir) (by omega)
        refine ⟨t.cuts[n]'hn_lt, List.getElem?_eq_getElem hn_lt, hri, hri1, h0, h1, hlt, hopen, hclose, ?_⟩
        rw [hopen, hclose]
        simp only [Option.some.injEq]
        set r0 := (t.cuts[n]'hn_lt)[i]'hri
        set r1 := (t.cuts[n]'hn_lt)[i + 1]'hri1
        have hsum : r0 + (r1 - r0 - 1) = r1 - 1 := by omega
        have hper := altSeq_dir_period base r0 (r1 - r0 - 1) (by omega)
        have hper' : (base.items[r1 - 1]'h1).dir =
            if (r1 - r0 - 1) % 2 = 0 then (base.items[r0]'h0).dir else (base.items[r0]'h0).dir.flip := by
          simpa [hsum] using hper
        rw [hper']
        by_cases hodd : (r1 - r0) % 2 = 1
        · have heven : (r1 - r0 - 1) % 2 = 0 := by omega
          simp [hodd, heven]
        · have hne : (r1 - r0 - 1) % 2 ≠ 0 := by omega
          have hnf : (base.items[r0]'h0).dir ≠ (base.items[r0]'h0).dir.flip := by
            cases (base.items[r0]'h0).dir <;> decide
          simp [hodd, hne, hnf]

/-- 塔上衔接交替律（任意正深度、任意相邻块）：前块收笔方向与后块起笔方向恒相反，不依赖块长奇偶。 -/
theorem tower_seam_alternates {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    {i : Nat} (hi1 : i + 1 < d.steps.length) :
    readClose d i = (readOpen d (i + 1)).map Dir.flip := by
  obtain ⟨row, hrow, hri, hri1, h0, h1, hlt, _, hcl, _⟩ :=
    tower_open_close_iff_odd t n cert d hext (by omega : i < d.steps.length)
  obtain ⟨row', hrow', hri1', hri2', h0', _, _, hop', _, _⟩ :=
    tower_open_close_iff_odd t n cert d hext hi1
  rw [hrow] at hrow'
  cases hrow'
  rw [hcl, hop']
  simp only [Option.map_some, Option.some.injEq]
  have hch := List.isChain_iff_getElem.mp base.alternating (row[i + 1]'hri1 - 1) (by omega)
  have hsucc : row[i + 1]'hri1 - 1 + 1 = row[i + 1]'hri1 := by omega
  have hneq : (base.items[row[i + 1]'hri1 - 1]'h1).dir ≠ (base.items[row[i + 1]'hri1]'h0').dir := by
    simpa [hsucc] using hch
  cases ha : (base.items[row[i + 1]'hri1 - 1]'h1).dir <;>
    cases hb : (base.items[row[i + 1]'hri1]'h0').dir <;> simp_all [Dir.flip]

/-- 塔上七候选一致域充分定理：若第 `i` 块含奇数个底层段，且该粗化段满足净价格方向与起笔方向一致，则 C1 至 C7 在该位置全部相等。 -/
theorem tower_all_seven_agree_on_odd_aligned {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    {i : Nat} (hi : i < d.steps.length)
    (hodd : ∀ row, t.cuts[n]? = some row → ∀ (hri : i < row.length) (hri1 : i + 1 < row.length),
      (row[i + 1]'hri1 - row[i]'hri) % 2 = 1)
    (hprice : (d.steps[i]'hi).priceDir? = some (d.steps[i]'hi).dir) :
    readClose d i = readOpen d i ∧
    readPrice d i = readOpen d i ∧
    readOpenClose d i = readOpen d i ∧
    readOpenPrice d i = readOpen d i ∧
    readClosePrice d i = readOpen d i ∧
    readAllThree d i = readOpen d i := by
  obtain ⟨row, hrow, hri, hri1, _, _, _, _, _, hiff⟩ :=
    tower_open_close_iff_odd t n cert d hext hi
  have hc : readClose d i = readOpen d i := (hiff.mpr (hodd row hrow hri hri1)).symm
  have hp : readPrice d i = readOpen d i := by
    unfold readPrice readOpen
    rw [List.getElem?_eq_getElem hi]
    simp [hprice]
  refine ⟨hc, hp, ?_, ?_, ?_, ?_⟩
  · unfold readOpenClose; rw [hc]; cases readOpen d i <;> simp
  · unfold readOpenPrice; rw [hp]; cases readOpen d i <;> simp
  · unfold readClosePrice; rw [hc, hp]; cases readOpen d i <;> simp
  · unfold readAllThree; rw [hc, hp]; cases readOpen d i <;> simp

/-- 奇数块并非三者一致的充分条件（反例 1，3 段平端折线，最短 `n = 3`）：
在 `sameLevelRule 0` 规范塔上，3 段折线 `[10, 20, 5, 10]` 的粗块含奇数（3）段，起笔 = 收笔 = `.up`，但净价方向 = `none`。 -/
private def mkSeg (i : Nat) (a b : Int) : Seg Int :=
  ⟨if a < b then .up else .down,
   ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i, i, le_rfl⟩, a, b,
   ⟨min_le_left .., le_max_left ..⟩,
   ⟨min_le_right .., le_max_right ..⟩⟩

private def segsOfPath (path : List Int) : List (Seg Int) :=
  (path.zip path.tail).zipIdx.map fun ((a, b), i) => mkSeg i a b

def odd3FlatBase : AltSeq Int := ⟨segsOfPath [10, 20, 5, 10], by decide⟩
def odd3FlatZig : Zigzag Int := ⟨odd3FlatBase, by decide⟩
def odd3FlatRow : CutChain odd3FlatBase.items.length := ⟨[0, 3], by decide, by decide, by decide⟩
def odd3FlatTower : LevelTower (sameLevelRule 0 noCapRule) .firstSegment odd3FlatBase :=
  ⟨⟨[odd3FlatRow], by decide⟩, by decide, by decide⟩

theorem odd3_zigzag_flat_price_ne_open :
    odd3FlatBase.items.length = 3 ∧
    ValidDecomp odd3FlatTower = true ∧ IsCanonical odd3FlatTower = true ∧
    (((odd3FlatTower.stages?).get (by decide)).2.items[0]?.map Seg.dir) = some .up ∧
    odd3FlatTower.closingDir? 1 0 = some .up ∧
    (((odd3FlatTower.stages?).get (by decide)).2.items[0]?.bind Seg.priceDir?) = none := by decide

/-- 奇数块并非三者一致的充分条件（反例 2，5 段带前导折线）：
在默认九段规则 `carryNineRule CarryNineParams.default` 规范塔上，5 段块 `[0, 5)`（含 1 个前导段 + 3 段核 + 1 段延伸，共 5 段奇数！）
有起笔 = 收笔 = `.up`，但净价由 20 降到 18，`priceDir? = some .down`（与起收笔严格相反）。 -/
def odd5OppBase : AltSeq Int := ⟨segsOfPath [20, 25, 10, 14, 11, 18, 16], by decide⟩
def odd5OppZig : Zigzag Int := ⟨odd5OppBase, by decide⟩
def odd5OppRow : CutChain odd5OppBase.items.length := ⟨[0, 5], by decide, by decide, by decide⟩
def ruleCNDef0 : BlockRule.{0} := carryNineRule CarryNineParams.default
def odd5OppTower : LevelTower ruleCNDef0 .firstSegment odd5OppBase :=
  ⟨⟨[odd5OppRow], by decide⟩, by decide, by decide⟩

def odd5OppStage := (odd5OppTower.stages?).get (by decide)

theorem odd5_zigzag_lead_price_opp_open :
    ValidDecomp odd5OppTower = true ∧ IsCanonical odd5OppTower = true ∧
    (odd5OppStage.2.items[0]?.map Seg.dir) = some .up ∧
    odd5OppTower.closingDir? 1 0 = some .up ∧
    (odd5OppStage.2.items[0]?.bind Seg.priceDir?) = some .down := by decide

/-- 最短四段见证：在 `carryNineRule {default with timing := .seeded, entry := .requireEntry}` 规范塔上，
仅需 4 条底层折线段即可同时构造：(a) 三者两两不同（起笔 `.up`、收笔 `.down`、净价 `none`）；(b) 起笔与净价同为 `.up`、收笔为 `.down`。 -/
def ruleSeedReq : BlockRule.{0} :=
  carryNineRule {CarryNineParams.default with timing := .seeded, entry := .requireEntry}

def even4All3Base : AltSeq Int := ⟨segsOfPath [5, 20, 12, 18, 5], by decide⟩
def even4All3Zig : Zigzag Int := ⟨even4All3Base, by decide⟩
def even4All3Row : CutChain even4All3Base.items.length := ⟨[0, 4], by decide, by decide, by decide⟩
def even4All3Tower : LevelTower ruleSeedReq .firstSegment even4All3Base :=
  ⟨⟨[even4All3Row], by decide⟩, by decide, by decide⟩

theorem shortest4_all_three_distinct :
    even4All3Base.items.length = 4 ∧
    ValidDecomp even4All3Tower = true ∧ IsCanonical even4All3Tower = true ∧
    (((even4All3Tower.stages?).get (by decide)).2.items[0]?.map Seg.dir) = some .up ∧
    even4All3Tower.closingDir? 1 0 = some .down ∧
    (((even4All3Tower.stages?).get (by decide)).2.items[0]?.bind Seg.priceDir?) = none := by decide

def even4OpenPriceBase : AltSeq Int := ⟨segsOfPath [4, 20, 12, 18, 5], by decide⟩
def even4OpenPriceZig : Zigzag Int := ⟨even4OpenPriceBase, by decide⟩
def even4OpenPriceRow : CutChain even4OpenPriceBase.items.length := ⟨[0, 4], by decide, by decide, by decide⟩
def even4OpenPriceTower : LevelTower ruleSeedReq .firstSegment even4OpenPriceBase :=
  ⟨⟨[even4OpenPriceRow], by decide⟩, by decide, by decide⟩

theorem shortest4_open_eq_price_ne_close :
    even4OpenPriceBase.items.length = 4 ∧
    ValidDecomp even4OpenPriceTower = true ∧ IsCanonical even4OpenPriceTower = true ∧
    (((even4OpenPriceTower.stages?).get (by decide)).2.items[0]?.map Seg.dir) = some .up ∧
    even4OpenPriceTower.closingDir? 1 0 = some .down ∧
    (((even4OpenPriceTower.stages?).get (by decide)).2.items[0]?.bind Seg.priceDir?) = some .up := by decide

/-- 精确下界定理：对任意满足三段下界（每个合法块长 ≥ 3）的规则，单块起笔与收笔分歧至少需要 4 条底层段（因为 3 段为奇数长，必同向）。 -/
theorem min_base_len_open_ne_close_block {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t 1 cert = some d)
    (hmin3 : ∀ row, t.cuts[0]? = some row → ∀ k (hk : k + 1 < row.length),
      row[k]'(by omega) + 3 ≤ row[k + 1]'hk)
    {i : Nat} (hi : i < d.steps.length)
    (hne : readOpen d i ≠ readClose d i) :
    4 ≤ base.items.length := by
  obtain ⟨row, hrow, hri, hri1, _, h1, hlt, _, _, hiff⟩ :=
    tower_open_close_iff_odd t 0 cert d hext hi
  have hge3 := hmin3 row hrow i hri1
  have hnotodd : (row[i + 1]'hri1 - row[i]'hri) % 2 ≠ 1 := fun ho => hne (hiff.mpr ho)
  omega

/-- 精确下界定理：在 `oscillationPoint` 深度 1 处（`cut ≥ 3`），任意满足三段下界的规则若产生起笔与收笔分歧，至少需要 10 条底层段（`3 + 3 + 4`）。 -/
theorem min_base_len_oscillation_open_ne_close {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t 1 cert = some d)
    (hmin3 : ∀ row, t.cuts[0]? = some row → ∀ k (hk : k + 1 < row.length),
      row[k]'(by omega) + 3 ≤ row[k + 1]'hk)
    {cut : Nat} (hge3 : 3 ≤ cut) (hcut : cut ≤ d.steps.length)
    (hne : readOpen d (cut - 1) ≠ readClose d (cut - 1)) :
    10 ≤ base.items.length := by
  obtain ⟨row, hrow, hri, hri1, _, h1, _, _, _, hiff⟩ :=
    tower_open_close_iff_odd t 0 cert d hext (by omega : cut - 1 < d.steps.length)
  have hnotodd : (row[cut - 1 + 1]'hri1 - row[cut - 1]'hri) % 2 ≠ 1 := fun ho => hne (hiff.mpr ho)
  have hb0 : row[0]'(by omega) + 3 ≤ row[1]'(by omega) := hmin3 row hrow 0 (by omega)
  have hb1 : row[1]'(by omega) + 3 ≤ row[2]'(by omega) := hmin3 row hrow 1 (by omega)
  have hblast : row[cut - 1]'hri + 3 ≤ row[cut - 1 + 1]'hri1 := hmin3 row hrow (cut - 1) hri1
  have hmono : ∀ (b a : Nat) (ha : a < row.length) (hb : b < row.length), a ≤ b → row[a]'ha ≤ row[b]'hb := by
    intro b
    induction b with
    | zero =>
      intro a ha hb hab
      have h0 : a = 0 := by omega
      subst h0
      exact le_rfl
    | succ b ih =>
      intro a ha hb hab
      by_cases he : a = b + 1
      · subst he; exact le_rfl
      · have hstep := hmin3 row hrow b hb
        have hprev := ih a ha (by omega) (by omega)
        omega
  have h2le : row[2]'(by omega) ≤ row[cut - 1]'hri := hmono (cut - 1) 2 (by omega) hri (by omega)
  have hge4 : row[cut - 1]'hri + 4 ≤ row[cut - 1 + 1]'hri1 := by omega
  omega

end TowerAgreement

#print axioms readOpen_mirror
#print axioms readClose_mirror
#print axioms readPrice_mirror
#print axioms readOpenClose_mirror
#print axioms readOpenPrice_mirror
#print axioms readClosePrice_mirror
#print axioms readAllThree_mirror
#print axioms oscillationPointWith_mirror
#print axioms firstPointWith_mirror
#print axioms firstPointNoConnDir_mirror
#print axioms readPriceBiasUp_not_mirror
#print axioms depth0_close_eq_open
#print axioms seg_priceDir?_eq_open_iff
#print axioms segment_toSeg_priceDir?
#print axioms depth0_all_seven_agree_of_aligned
#print axioms depth0_flat_price_ne_open
#print axioms tower_open_close_iff_odd
#print axioms tower_seam_alternates
#print axioms tower_all_seven_agree_on_odd_aligned
#print axioms odd3_zigzag_flat_price_ne_open
#print axioms odd5_zigzag_lead_price_opp_open
#print axioms shortest4_all_three_distinct
#print axioms shortest4_open_eq_price_ne_close
#print axioms min_base_len_open_ne_close_block
#print axioms min_base_len_oscillation_open_ne_close

end Research2555.Structure
