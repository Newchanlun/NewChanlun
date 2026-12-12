module

public import ChanLab.Proved.Signal.StructIso.Core
public import ChanLab.Proved.Signal.StructIso.Transport
import Chan.Proofs.CenterBasics
import Chan.Proofs.CenterBasicsDual
import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.DirectionReadersDefs

/-! # 分解的逐项读数传输（#2770） -/

namespace ChanLab.Signal.CenterTransport

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics
open Chan.Proofs.DirectionReadersStructure Chan.Proofs.SignalBasics
open Chan.Proofs.SecondPointCandidatesMirror
open ChanLab.Tower

universe u

public section

/- 两个入口只交出读数用到的字段。阶段和第三点不需要完成块；第一点和
   第二点还需要完成块、收笔和力度判定的对应关系。这里不另造第三张证书。 -/

theorem mapAhead {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (side : Dir) (x y : A) :
    ahead side (f.apply x) (f.apply y) = ahead side x y := by
  cases side <;> simp [ahead, emb_lt_iff]

theorem mapEdge {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (side : Dir) (b : Bar A) :
    edge side (mapBarEmb f b) = f.apply (edge side b) := by
  cases side <;> rfl

theorem prices {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (hsteps : d'.steps = d.steps.map (Seg.mapEmb f)) (i : Nat) :
    d'.prices? i = (d.prices? i).map (fun p => (f.apply p.1, f.apply p.2)) := by
  unfold Decomposition.prices?
  have hlen : d'.steps.length = d.steps.length := by rw [hsteps, List.length_map]
  by_cases hi : i < d.steps.length
  · have hi' : i < d'.steps.length := by omega
    simp only [hi, hi', ↓reduceDIte, Option.map_some]
    have hbd := (d.ledger.price ⟨i, hi⟩).bound
    have hbd' := (d'.ledger.price ⟨i, hi'⟩).bound
    have hget : d'.steps[i]'hi' = Seg.mapEmb f (d.steps[i]'hi) := by
      simp [hsteps]
    rw [hbd.1, hbd.2, hbd'.1, hbd'.2, hget]
    rfl
  · have hi' : ¬ i < d'.steps.length := by omega
    simp [hi, hi']

theorem recent {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (hcenters : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f)) (since cut : Nat) :
    d'.recent since cut = (d.recent since cut).map (centerMapEmb f) := by
  unfold Decomposition.recent
  rw [hcenters, List.filter_map]
  have hcomp : (fun z : Center B => decide (since ≤ z.start ∧ z.start + 3 ≤ cut)) ∘ centerMapEmb f =
      (fun z : Center A => decide (since ≤ z.start ∧ z.start + 3 ≤ cut)) := by
    funext z; rfl
  rw [hcomp, List.getLast?_map]

/-- 阶段 `phaseAt` 逐切点不变。 -/
theorem phase {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (hsteps : d'.steps = d.steps.map (Seg.mapEmb f))
    (horigin : d'.origin = d.origin)
    (hcenters : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f)) (cut : Nat) :
    phaseAt d' cut = phaseAt d cut := by
  unfold phaseAt
  have hlen : d'.steps.length = d.steps.length := by rw [hsteps, List.length_map]
  rw [horigin, hlen, recent hcenters]
  split
  · rfl
  · cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      simp only [Option.map_some, centerMapEmb_stop]
      split
      · rfl
      · rw [hsteps, List.getElem?_map]
        cases d.steps[cut - 1]? with
        | none => rfl
        | some s =>
          simp only [Option.map_some]
          have heq : (centerMapEmb f z).extendsWith (Seg.mapEmb f s) ↔ z.extendsWith s := by
            simp only [Center.extendsWith, centerMapEmb_core, Seg.mapEmb]
            exact mapBarEmb_overlaps f z.core s.range
          by_cases he : z.extendsWith s
          · simp [he, heq.mpr he]
          · simp [he, show ¬ (centerMapEmb f z).extendsWith (Seg.mapEmb f s) from fun hc => he (heq.mp hc)]

/-- `thirdGeometry` 逐切点不变。 -/
theorem geometry {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (hsteps : d'.steps = d.steps.map (Seg.mapEmb f))
    (horigin : d'.origin = d.origin)
    (hcenters : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f)) (side : Dir) (cut : Nat) :
    thirdGeometry d' side cut = thirdGeometry d side cut := by
  unfold thirdGeometry
  by_cases hlt : cut < 2
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, horigin, recent hcenters, prices hsteps]
    cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      cases d.prices? (cut - 2) with
      | none => rfl
      | some pr =>
        rcases pr with ⟨entry, ex⟩
        simp only [Option.map_some, hsteps, centerMapEmb_stop, thirdAt_mapEmb]
        congr 1
        by_cases hstop : (cut - 2 == z.stop) = true
        · simp [hstop]
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
          have hex : (d.steps.map (Seg.mapEmb f)).extract (centerMapEmb f z).start (cut - 2) =
              (d.steps.extract z.start (cut - 2)).map (Seg.mapEmb f) := by
            simp [List.extract, centerMapEmb_start]
          rw [hsteps, hex]
          cases d.steps.extract z.start (cut - 2) with
          | nil => rfl
          | cons a prior =>
            simp only [List.map_cons, List.map_map]
            have hmap : (Seg.range ∘ Seg.mapEmb f : Seg A → Bar B) =
                mapBarEmb f ∘ Seg.range := by
              funext s; rfl
            have hhull : hullInterval (Seg.mapEmb f a).range (prior.map (Seg.range ∘ Seg.mapEmb f)) =
                mapBarEmb f (hullInterval a.range (prior.map Seg.range)) := by
              rw [hmap, ← List.map_map]
              exact mapBarEmb_hullInterval f a.range (prior.map Seg.range)
            rw [hhull]
            simp only [mapBarEmb, f.le_iff]

/-- `thirdPoint` 逐切点不变。 -/
theorem third {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (hsteps : d'.steps = d.steps.map (Seg.mapEmb f))
    (horigin : d'.origin = d.origin)
    (hcenters : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f)) (side : Dir) (cut : Nat) :
    thirdPoint d' side cut = thirdPoint d side cut := by
  unfold thirdPoint
  rw [geometry hsteps horigin hcenters side cut, phase hsteps horigin hcenters cut, phase hsteps horigin hcenters (cut - 2)]

/-- `oscillationPoint` 逐切点不变。 -/
theorem oscillation {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (hsteps : d'.steps = d.steps.map (Seg.mapEmb f))
    (horigin : d'.origin = d.origin)
    (hcenters : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f)) (side : Dir) (cut : Nat) :
    oscillationPoint d' side cut = oscillationPoint d side cut := by
  unfold oscillationPoint
  rw [phase hsteps horigin hcenters cut, horigin, recent hcenters, hsteps,
      List.getElem?_map, prices hsteps]
  cases d.recent d.origin cut with
  | none => rfl
  | some z =>
    cases d.steps[cut - 1]? with
    | none => rfl
    | some a =>
      cases d.prices? (cut - 1) with
      | none => rfl
      | some pr =>
        rcases pr with ⟨_, p⟩
        simp only [Option.map_some, centerMapEmb_core, mapEdge, mapAhead, Center.extendsWith]
        have hdir : (Seg.mapEmb f a).dir = a.dir := rfl
        have hrng : (Seg.mapEmb f a).range = mapBarEmb f a.range := rfl
        rw [hdir, hrng]
        have hov : (a.dir = side.flip ∧ overlaps (mapBarEmb f z.core) (mapBarEmb f a.range)) ↔
            (a.dir = side.flip ∧ overlaps z.core a.range) :=
          and_congr Iff.rfl (mapBarEmb_overlaps f z.core a.range)
        rw [decide_eq_decide.mpr hov]

/-- 确认版震荡买/卖点逐切点不变。 -/
theorem confirmed {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (hsteps : d'.steps = d.steps.map (Seg.mapEmb f))
    (horigin : d'.origin = d.origin)
    (hcenters : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f)) (cut : Nat) :
    isConfirmedOscillationBuy d' cut = isConfirmedOscillationBuy d cut ∧
    isConfirmedOscillationSell d' cut = isConfirmedOscillationSell d cut := by
  have hstep : ∀ side, (d'.steps[cut]?).any (fun s => s.dir == side) =
      (d.steps[cut]?).any (fun s => s.dir == side) := by
    intro side
    rw [hsteps, List.getElem?_map]
    cases d.steps[cut]? <;> rfl
  unfold isConfirmedOscillationBuy isConfirmedOscillationSell isOscillationBuy isOscillationSell
  exact ⟨congrArg₂ (· && ·) (oscillation hsteps horigin hcenters .up cut) (hstep .up),
         congrArg₂ (· && ·) (oscillation hsteps horigin hcenters .down cut) (hstep .down)⟩

theorem trend {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) {xs : List (Seg A)} {xs' : List (Seg B)}
    (b : Finished xs) (b' : Finished xs')
    (hcs : b'.centers = b.centers.map (centerMapEmb f)) :
    classifyTrend b' = classifyTrend b := by
  unfold classifyTrend
  rw [hcs]
  cases hbc : b.centers with
  | nil => rfl
  | cons c1 rest =>
    cases rest with
    | nil => rfl
    | cons c2 rest2 =>
      let pairs := (c1 :: c2 :: rest2).zip (c2 :: rest2)
      let pairs' := (centerMapEmb f c1 :: centerMapEmb f c2 :: rest2.map (centerMapEmb f)).zip
        (centerMapEmb f c2 :: rest2.map (centerMapEmb f))
      have hzip : pairs' = pairs.map (fun p => (centerMapEmb f p.1, centerMapEmb f p.2)) := by
        show (List.map (centerMapEmb f) (c1 :: c2 :: rest2)).zip
          (List.map (centerMapEmb f) (c2 :: rest2)) = _
        exact List.zip_map
      have hallUp : pairs'.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) =
          pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) := by
        rw [hzip, List.all_map]
        congr 1; funext p
        simp only [Function.comp_apply, zZone_mapEmb, coreHullMapEmb]
        exact decide_eq_decide.mpr (mapBarEmb_gapUp f p.1.zZone.hull p.2.zZone.hull)
      have hallDn : pairs'.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) =
          pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) := by
        rw [hzip, List.all_map]
        congr 1; funext p
        simp only [Function.comp_apply, zZone_mapEmb, coreHullMapEmb]
        exact decide_eq_decide.mpr (mapBarEmb_gapDown f p.1.zZone.hull p.2.zZone.hull)
      change (if (pairs'.all fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) = true then some TrendKind.uptrend
              else if (pairs'.all fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = true then some TrendKind.downtrend
              else none) =
             (if (pairs.all fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) = true then some TrendKind.uptrend
              else if (pairs.all fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = true then some TrendKind.downtrend
              else none)
      rw [hallUp, hallDn]

/-- 在对应保序力度判定 `hj` 配合时，一类点 `firstPoint` 逐切点不变。 -/
theorem first {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (hsteps : d'.steps = d.steps.map (Seg.mapEmb f))
    (horigin : d'.origin = d.origin)
    (hcenters : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f))
    (hcompleted : d'.ledger.completed.map (fun b => (b.first, b.stop, b.centers)) =
      d.ledger.completed.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f))))
    (hclosing : ∀ i, d'.closingDir? i = d.closingDir? i)
    {jA : StrengthJudge A} {jB : StrengthJudge B}
    (hj : ∀ z i k, jB d' (centerMapEmb f z) i k = jA d z i k)
    (side : Dir) (cut : Nat) :
    firstPoint d' jB side cut = firstPoint d jA side cut := by
  unfold firstPoint
  dsimp only
  rw [horigin, phase hsteps horigin hcenters cut]
  congr 1
  have haux : ∀ (bs : List (Finished d.steps)) (bs' : List (Finished d'.steps)),
      bs'.map (fun b => (b.first, b.stop, b.centers)) =
        bs.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f))) →
      bs'.any (fun b =>
        decide (b.stop = cut ∧ classifyTrend b = some (match side with | .up => .downtrend | .down => .uptrend)) &&
          match b.centers.reverse, d'.closingDir? (cut - 1), d'.prices? (cut - 1) with
          | z :: prev :: _, some closing, some (_, lastPrice) =>
            decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
              firstExit z side.flip lastPrice &&
              (List.range (z.start - prev.stop)).any fun n =>
                let i := prev.stop + n
                (d'.steps[i]?).any fun connector =>
                  decide (connector.dir = closing) && jB d' z i (cut - 1)
          | _, _, _ => false) =
      bs.any (fun b =>
        decide (b.stop = cut ∧ classifyTrend b = some (match side with | .up => .downtrend | .down => .uptrend)) &&
          match b.centers.reverse, d.closingDir? (cut - 1), d.prices? (cut - 1) with
          | z :: prev :: _, some closing, some (_, lastPrice) =>
            decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
              firstExit z side.flip lastPrice &&
              (List.range (z.start - prev.stop)).any fun n =>
                let i := prev.stop + n
                (d.steps[i]?).any fun connector =>
                  decide (connector.dir = closing) && jA d z i (cut - 1)
          | _, _, _ => false) := by
    intro bs
    induction bs with
    | nil =>
      intro bs' hmap
      cases bs' with
      | nil => rfl
      | cons _ _ => simp at hmap
    | cons b rest ih =>
      intro bs' hmap
      cases bs' with
      | nil => simp at hmap
      | cons b' rest' =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨⟨_, hstop, hcs⟩, hrest⟩
        simp only [List.any_cons]
        congr 1
        · rw [hstop, trend f b b' hcs, hcs, ← List.map_reverse,
              hclosing, prices hsteps]
          congr 1
          cases b.centers.reverse with
          | nil => rfl
          | cons z tl =>
            cases tl with
            | nil => rfl
            | cons prev restC =>
              cases d.closingDir? (cut - 1) with
              | none => rfl
              | some closing =>
                cases d.prices? (cut - 1) with
                | none => rfl
                | some pr =>
                  rcases pr with ⟨_, lastPrice⟩
                  simp only [List.map_cons, Option.map_some, centerMapEmb_stop, centerMapEmb_start,
                    firstExit, centerMapEmb_core, mapEdge, mapAhead]
                  congr 1
                  congr 1; funext n
                  rw [hsteps, List.getElem?_map]
                  cases d.steps[prev.stop + n]? with
                  | none => rfl
                  | some conn =>
                    simp only [Option.map_some, Option.any_some]
                    have hd : (Seg.mapEmb f conn).dir = conn.dir := rfl
                    rw [hd, hj z (prev.stop + n) (cut - 1)]
        · exact ih rest' hrest
  exact haux d.ledger.completed d'.ledger.completed hcompleted

/-- 在对应保序力度判定 `hj` 配合时，二类点强弱分级 `secondStrength?` 逐切点不变（宇宙 0）。 -/
theorem second {A B : Type} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (hsteps : d'.steps = d.steps.map (Seg.mapEmb f))
    (horigin : d'.origin = d.origin)
    (hcenters : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f))
    (hcompleted : d'.ledger.completed.map (fun b => (b.first, b.stop, b.centers)) =
      d.ledger.completed.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f))))
    (hclosing : ∀ i, d'.closingDir? i = d.closingDir? i)
    {jA : StrengthJudge A} {jB : StrengthJudge B}
    (hj : ∀ z i k, jB d' (centerMapEmb f z) i k = jA d z i k)
    (side : Dir) (cut : Nat) :
    secondStrength? d' jB side cut = secondStrength? d jA side cut := by
  unfold secondStrength?
  rw [first hsteps horigin hcenters hcompleted hclosing hj side (cut - 2), phase hsteps horigin hcenters cut]
  split
  · rfl
  · rw [hsteps, List.getElem?_map, List.getElem?_map, prices hsteps, prices hsteps,
        recent hcenters]
    cases d.steps[cut - 2]? with
    | none => rfl
    | some reb =>
      cases d.steps[cut - 1]? with
      | none => rfl
      | some tst =>
        cases d.prices? (cut - 3) with
        | none => rfl
        | some pr1 =>
          cases d.prices? (cut - 1) with
          | none => rfl
          | some pr2 =>
            cases d.recent 0 (cut - 2) with
            | none => rfl
            | some z =>
              rcases pr1 with ⟨_, p1⟩
              rcases pr2 with ⟨_, p2⟩
              simp only [Option.map_some, bind, Option.bind, centerMapEmb_core, Seg.mapEmb,
                mapEdge, mapAhead]

/-- `phaseAt` 在序对偶分解 `IsDualDecomp` 下不变。 -/
theorem dualPhase {P : Type u} [LinearOrder P]
    {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    phaseAt d' cut = phaseAt d cut := by
  unfold phaseAt
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  have hrec : d'.recent d.origin cut = (d.recent d.origin cut).map Center.dual := by
    unfold Decomposition.recent
    rw [h.centersEq, List.filter_map, List.getLast?_map]; rfl
  rw [h.originEq, hlen, hrec]
  by_cases hbd : (cut < d.origin || d.steps.length < cut) = true
  · simp [hbd]
  · have hbdf : (cut < d.origin || d.steps.length < cut) = false := Bool.eq_false_iff.mpr hbd
    simp only [hbdf, Bool.false_eq_true, ↓reduceIte]
    cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      simp only [Option.map_some, dual_stop]
      by_cases hcz : cut ≤ z.stop
      · simp [hcz]
      · simp only [hcz, ↓reduceIte, h.stepsEq, List.getElem?_map]
        cases d.steps[cut - 1]? with
        | none => rfl
        | some s =>
          simp only [Option.map_some]
          have hext : z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by
            unfold Center.extendsWith
            rw [dual_core z]
            exact dualBar_overlaps z.core s.range
          by_cases he : z.extendsWith s
          · have he' := hext.mpr he
            simp only [he, he', ↓reduceIte]
          · have he' : ¬ z.dual.extendsWith (dualSeg s) := fun hc => he (hext.mp hc)
            simp only [he, he', ↓reduceIte]


/-- 震荡点沿主线的序对偶交换方向。 -/
theorem dualOscillation {P : Type u} [LinearOrder P]
    {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (side : Dir) (cut : Nat) :
    oscillationPoint d' side.flip cut = oscillationPoint d side cut := by
  rw [← Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq,
      ← Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq]
  exact oscillationPointWith_mirror readOpen_mirror h side cut

end

end ChanLab.Signal.CenterTransport
