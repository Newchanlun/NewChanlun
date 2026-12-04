import ChanExplore.SplitNine
import ChanExplore.RegroupLaws

namespace ChanExplore.SplitNine

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup

/-!
# 单变量九段三分原型（`splitNineRule`）的保序不变性、镜像不变性与补充内核见证

本文件补齐五项 `InterfaceLaws` 中其余两项（`orderInvariant` 与 `mirrorInvariant`），
与 `SplitNine.lean` 的 `contracts`、`stable` 合并为四项成立律 `splitNine_four_interface_laws`
（而第五项 `seeded` 已由 `splitNine_seeded_false_witness` 在真实走塔块上证伪）。
同时补充 13 段深度 2 见证（`depth2Witness13`）与非共端中间块不成核见证。
-/

section OrderInvariant

universe u
variable {A B : Type u} [LinearOrder A] [LinearOrder B]

private theorem emb_lt_iff (f : OrderEmb A B) (x y : A) :
    f.apply x < f.apply y ↔ x < y := by
  simp only [lt_iff_le_not_ge, f.le_iff]

private theorem emb_max (f : OrderEmb A B) (x y : A) :
    f.apply (max x y) = max (f.apply x) (f.apply y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right ((f.le_iff x y).mpr h)]
  · rw [max_eq_left h, max_eq_left ((f.le_iff y x).mpr h)]

private theorem emb_min (f : OrderEmb A B) (x y : A) :
    f.apply (min x y) = min (f.apply x) (f.apply y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left ((f.le_iff x y).mpr h)]
  · rw [min_eq_right h, min_eq_right ((f.le_iff y x).mpr h)]

private theorem seedBounds_mapEmb (f : OrderEmb A B) (a b c : Seg A) :
    seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f) =
      (f.apply (seedBounds a b c).1, f.apply (seedBounds a b c).2) := by
  simp only [seedBounds, Seg.mapEmb, mapBarEmb, emb_max, emb_min]

private theorem overlaps_mapEmb_iff (f : OrderEmb A B) (a b : Bar A) :
    overlaps (mapBarEmb f a) (mapBarEmb f b) ↔ overlaps a b := by
  simp only [overlaps, mapBarEmb, ← emb_max, ← emb_min, f.le_iff]

private theorem hullInterval_mapEmb (f : OrderEmb A B) (a : Bar A) (bs : List (Bar A)) :
    hullInterval (mapBarEmb f a) (bs.map (mapBarEmb f)) = mapBarEmb f (hullInterval a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b tail ih =>
    simp only [List.map_cons, hullInterval, List.foldl_cons]
    have hstep :
        (⟨min (mapBarEmb f a).lo (mapBarEmb f b).lo, max (mapBarEmb f a).hi (mapBarEmb f b).hi,
          le_trans (min_le_left _ _) (le_trans (mapBarEmb f a).ordered (le_max_left _ _))⟩ : Bar B) =
        mapBarEmb f ⟨min a.lo b.lo, max a.hi b.hi,
          le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩ := by
      simp only [mapBarEmb, emb_min, emb_max]
    rw [hstep]
    exact ih _

private theorem list_extract_map {α β : Type _} (g : α → β) (xs : List α) (i j : Nat) :
    (xs.map g).extract i j = (xs.extract i j).map g := by
  simp [List.extract, List.map_take, List.map_drop]

private theorem coarsen_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i j : Nat)
    (dir : CoarseDirPolicy) :
    BlockRule.coarsen (xs.map (Seg.mapEmb f)) i j dir =
      (BlockRule.coarsen xs i j dir).map (Seg.mapEmb f) := by
  unfold BlockRule.coarsen
  simp only [List.length_map, list_extract_map]
  split
  · cases xs.extract i j with
    | nil => rfl
    | cons a tail =>
      simp only [List.map_cons, Option.map_some, Seg.mapEmb, CoarseDirPolicy.dirOf]
      congr 1
      have hmap : (tail.map (Seg.mapEmb f)).map Seg.range = (tail.map Seg.range).map (mapBarEmb f) := by
        simp [List.map_map, Function.comp_def, Seg.mapEmb]
      have hsrc : ∀ (s0 : Span) (ts : List (Seg A)),
          (ts.map (Seg.mapEmb f)).foldl (fun src s => src.join s.source) s0 =
            ts.foldl (fun src s => src.join s.source) s0 := by
        intro s0 ts
        induction ts generalizing s0 with
        | nil => rfl
        | cons t tl ih => simp [Seg.mapEmb, ih]
      simp only [hmap, hullInterval_mapEmb, hsrc]
  · rfl

private theorem overlapsList_mapEmb_iff (f : OrderEmb A B) (a : Bar A) (bs : List (Bar A)) :
    overlapsList (mapBarEmb f a) (bs.map (mapBarEmb f)) ↔ overlapsList a bs := by
  have hlo : ∀ (x : A) (l : List (Bar A)),
      (l.map (mapBarEmb f)).foldl (fun acc b => max acc b.lo) (f.apply x) =
        f.apply (l.foldl (fun acc b => max acc b.lo) x) := by
    intro x l
    induction l generalizing x with
    | nil => rfl
    | cons b tl ih => simp only [List.map_cons, List.foldl_cons, mapBarEmb, ← emb_max, ih]
  have hhi : ∀ (x : A) (l : List (Bar A)),
      (l.map (mapBarEmb f)).foldl (fun acc b => min acc b.hi) (f.apply x) =
        f.apply (l.foldl (fun acc b => min acc b.hi) x) := by
    intro x l
    induction l generalizing x with
    | nil => rfl
    | cons b tl ih => simp only [List.map_cons, List.foldl_cons, mapBarEmb, ← emb_min, ih]
  unfold overlapsList
  simp only [mapBarEmb]
  rw [hlo, hhi, f.le_iff]

private def mapCenterEmb (f : OrderEmb A B) (z : Center A) : Center B :=
  ⟨z.start, z.a.mapEmb f, z.b.mapEmb f, z.c.mapEmb f, z.more.map (Seg.mapEmb f),
   by simpa only [seedBounds_mapEmb, f.le_iff] using z.seed,
   by
     intro s hs
     obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
     have hcore : (⟨(seedBounds (z.a.mapEmb f) (z.b.mapEmb f) (z.c.mapEmb f)).1,
       (seedBounds (z.a.mapEmb f) (z.b.mapEmb f) (z.c.mapEmb f)).2,
       by simpa only [seedBounds_mapEmb, f.le_iff] using z.seed⟩ : Bar B) =
       mapBarEmb f ⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ := by
       simp only [seedBounds_mapEmb, mapBarEmb]
     rw [hcore]
     exact (overlaps_mapEmb_iff f _ _).mpr (z.extension t ht)⟩

private theorem window?_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i j : Nat) :
    Center.window? (xs.map (Seg.mapEmb f)) i j =
      (Center.window? xs i j).map (mapCenterEmb f) := by
  unfold Center.window?
  simp only [List.length_map, list_extract_map]
  split
  · rfl
  · cases xs.extract i j with
    | nil => rfl
    | cons a r1 =>
      cases r1 with
      | nil => rfl
      | cons b r2 =>
        cases r2 with
        | nil => rfl
        | cons c tail =>
          simp only [List.map_cons]
          by_cases hs : (seedBounds a b c).1 ≤ (seedBounds a b c).2
          · have hs' : (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1 ≤
                (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2 := by
              simpa only [seedBounds_mapEmb, f.le_iff] using hs
            simp only [hs, hs', ↓reduceDIte]
            have hiff : (∀ s ∈ tail.map (Seg.mapEmb f),
                overlaps ⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                  (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hs'⟩ s.range) ↔
                (∀ t ∈ tail, overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ t.range) := by
              constructor
              · intro h t ht
                have := h (t.mapEmb f) (List.mem_map_of_mem ht)
                have hcore : (⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                    (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hs'⟩ : Bar B) =
                    mapBarEmb f ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ := by
                  simp only [seedBounds_mapEmb, mapBarEmb]
                rw [hcore] at this
                exact (overlaps_mapEmb_iff f _ _).mp this
              · intro h s hsm
                obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hsm
                have hcore : (⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                    (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hs'⟩ : Bar B) =
                    mapBarEmb f ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ := by
                  simp only [seedBounds_mapEmb, mapBarEmb]
                rw [hcore]
                exact (overlaps_mapEmb_iff f _ _).mpr (h t ht)
            by_cases he : ∀ t ∈ tail, overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ t.range
            · have he' := hiff.mpr he
              split_ifs
              · rfl
              · contradiction
            · have he' : ¬ ∀ s ∈ tail.map (Seg.mapEmb f),
                  overlaps ⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                    (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hs'⟩ s.range :=
                fun h => he (hiff.mp h)
              split_ifs
              · contradiction
              · rfl
          · have hs' : ¬ (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1 ≤
                (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2 := by
              simpa only [seedBounds_mapEmb, f.le_iff] using hs
            simp only [hs, hs', ↓reduceDIte]
            rfl

private theorem window?_isSome_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i j : Nat) :
    (Center.window? (xs.map (Seg.mapEmb f)) i j).isSome = (Center.window? xs i j).isSome := by
  rw [window?_mapEmb, Option.isSome_map]

private theorem firstSeedFrom_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i : Nat) :
    firstSeedFrom (xs.map (Seg.mapEmb f)) i = firstSeedFrom xs i := by
  unfold firstSeedFrom
  simp only [List.length_map, window?_isSome_mapEmb]

private theorem nineAt_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (s : Nat) :
    nineAt (xs.map (Seg.mapEmb f)) s = nineAt xs s := by
  unfold nineAt
  dsimp only
  rw [window?_isSome_mapEmb, coarsen_mapEmb, coarsen_mapEmb, coarsen_mapEmb]
  cases BlockRule.coarsen xs s (s + 3) .firstSegment with
  | none => rfl
  | some g1 =>
    cases BlockRule.coarsen xs (s + 3) (s + 6) .firstSegment with
    | none => rfl
    | some g2 =>
      cases BlockRule.coarsen xs (s + 6) (s + 9) .firstSegment with
      | none => rfl
      | some g3 =>
        simp only [Option.map_some, Seg.mapEmb]
        have h := overlapsList_mapEmb_iff f g1.range [g2.range, g3.range]
        simp only [List.map_cons, List.map_nil] at h
        rw [decide_eq_decide.mpr h]

private theorem atCarryCap_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i j : Nat) :
    atCarryCap CarryNineParams.default (xs.map (Seg.mapEmb f)) i j =
      atCarryCap CarryNineParams.default xs i j := by
  unfold atCarryCap carrySeed? carryStart CarryNineParams.default
  simp only [firstSeedFrom_mapEmb, window?_isSome_mapEmb]

private theorem extRun_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (s : Nat) :
    extRun (xs.map (Seg.mapEmb f)) s = extRun xs s := by
  unfold extRun
  rw [← List.map_drop]
  cases xs.drop s with
  | nil => rfl
  | cons a r1 =>
    cases r1 with
    | nil => rfl
    | cons b r2 =>
      cases r2 with
      | nil => rfl
      | cons c tail =>
        simp only [List.map_cons]
        by_cases hs : (seedBounds a b c).1 ≤ (seedBounds a b c).2
        · have hs' : (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1 ≤
              (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2 := by
            simpa only [seedBounds_mapEmb, f.le_iff] using hs
          simp only [hs, hs', ↓reduceDIte]
          congr 1
          have htw : ∀ l : List (Seg A),
              ((l.map (Seg.mapEmb f)).takeWhile (fun seg =>
                decide (overlaps ⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                  (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hs'⟩ seg.range))).length =
              (l.takeWhile (fun seg =>
                decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ seg.range))).length := by
            intro l
            induction l with
            | nil => rfl
            | cons x tl ih =>
              simp only [List.map_cons, List.takeWhile_cons]
              have heq : decide (overlaps ⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                  (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hs'⟩ (x.mapEmb f).range) =
                  decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ x.range) := by
                have hcore : (⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                    (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hs'⟩ : Bar B) =
                    mapBarEmb f ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ := by
                  simp only [seedBounds_mapEmb, mapBarEmb]
                rw [hcore]
                simp [Seg.mapEmb, overlaps_mapEmb_iff]
              rw [heq]
              cases decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ x.range) with
              | false => rfl
              | true => simp only [↓reduceIte, List.length_cons, ih]
          exact htw tail
        · have hs' : ¬ (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1 ≤
              (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2 := by
            simpa only [seedBounds_mapEmb, f.le_iff] using hs
          simp only [hs, hs', ↓reduceDIte]

private theorem blockExtWithin_mapEmb (f : OrderEmb A B) (bound : Nat) (xs : List (Seg A)) :
    blockExtWithin bound (xs.map (Seg.mapEmb f)) = blockExtWithin bound xs := by
  unfold blockExtWithin
  simp only [List.length_map, extRun_mapEmb]

private def mapCoreHullEmb (f : OrderEmb A B) (ch : CoreHull A) : CoreHull B :=
  ⟨mapBarEmb f ch.core, mapBarEmb f ch.hull,
   ⟨(f.le_iff _ _).mpr ch.inside.1, (f.le_iff _ _).mpr ch.inside.2⟩⟩

private theorem relPos_mapEmb (f : OrderEmb A B) (a b : CoreHull A) :
    relPos (mapCoreHullEmb f a) (mapCoreHullEmb f b) = relPos a b := by
  unfold relPos gapDown gapUp mapCoreHullEmb mapBarEmb
  simp only [emb_lt_iff]

private theorem zZone_mapEmb (f : OrderEmb A B) (z : Center A) :
    (mapCenterEmb f z).zZone = mapCoreHullEmb f z.zZone := by
  have hcover : (mapCenterEmb f z).cover = z.cover.map (Seg.mapEmb f) := rfl
  have hzsegs : (mapCenterEmb f z).zSegs = z.zSegs.map (Seg.mapEmb f) := by
    unfold Center.zSegs
    rw [hcover, List.filter_map]
    rfl
  have hcore : (mapCenterEmb f z).core = mapBarEmb f z.core := by
    simp only [Center.core, mapCenterEmb, seedBounds_mapEmb, mapBarEmb]
  have hfold : ∀ (acc : CoreHull A) (l : List (Seg A)),
      (l.map (Seg.mapEmb f)).foldl
        (fun x s => ⟨x.core,
          ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
            le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩)
        (mapCoreHullEmb f acc) =
      mapCoreHullEmb f (l.foldl
        (fun x s => ⟨x.core,
          ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
            le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩)
        acc) := by
    intro acc l
    induction l generalizing acc with
    | nil => rfl
    | cons s tl ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hstep :
          (⟨(mapCoreHullEmb f acc).core,
            ⟨min (mapCoreHullEmb f acc).hull.lo (s.mapEmb f).range.lo,
             max (mapCoreHullEmb f acc).hull.hi (s.mapEmb f).range.hi,
             le_trans (min_le_left _ _) (le_trans (mapCoreHullEmb f acc).hull.ordered (le_max_left _ _))⟩,
            le_trans (min_le_left _ _) (mapCoreHullEmb f acc).inside.1,
            le_trans (mapCoreHullEmb f acc).inside.2 (le_max_left _ _)⟩ : CoreHull B) =
          mapCoreHullEmb f ⟨acc.core,
            ⟨min acc.hull.lo s.range.lo, max acc.hull.hi s.range.hi,
             le_trans (min_le_left _ _) (le_trans acc.hull.ordered (le_max_left _ _))⟩,
            le_trans (min_le_left _ _) acc.inside.1,
            le_trans acc.inside.2 (le_max_left _ _)⟩ := by
        simp only [mapCoreHullEmb, Seg.mapEmb, mapBarEmb, emb_min, emb_max]
      rw [hstep]
      exact ih _
  unfold Center.zZone
  rw [hzsegs]
  have hinit : (⟨(mapCenterEmb f z).core, (mapCenterEmb f z).core, le_refl _, le_refl _⟩ : CoreHull B) =
      mapCoreHullEmb f ⟨z.core, z.core, le_refl _, le_refl _⟩ := by
    simp only [mapCoreHullEmb, hcore]
  rw [hinit]
  exact hfold _ _

private theorem expandsWith_mapEmb (f : OrderEmb A B) (z next : Center A) :
    expandsWith (mapCenterEmb f z) (mapCenterEmb f next) = expandsWith z next := by
  unfold expandsWith
  rw [zZone_mapEmb, zZone_mapEmb, relPos_mapEmb]

private theorem thirdShapeAt_mapEmb (f : OrderEmb A B) (z : Center A) (d : Dir)
    (xs : List (Seg A)) (k : Nat) :
    (mapCenterEmb f z).thirdShapeAt d (xs.map (Seg.mapEmb f)) k = z.thirdShapeAt d xs k := by
  have hstop : (mapCenterEmb f z).stop = z.stop := by
    simp [Center.stop, Center.cover, mapCenterEmb]
  have hcov : (mapCenterEmb f z).cover = z.cover.map (Seg.mapEmb f) := rfl
  have hstart : (mapCenterEmb f z).start = z.start := rfl
  have hcore : (mapCenterEmb f z).core = mapBarEmb f z.core := by
    simp only [Center.core, mapCenterEmb, seedBounds_mapEmb, mapBarEmb]
  have hinj : Function.Injective (Seg.mapEmb f) := by
    intro s1 s2 h
    cases s1 with | mk d1 r1 sp1 =>
    cases s2 with | mk d2 r2 sp2 =>
    cases r1 with | mk lo1 hi1 o1 =>
    cases r2 with | mk lo2 hi2 o2 =>
    simp only [Seg.mapEmb, mapBarEmb, Seg.mk.injEq, Bar.mk.injEq] at h
    have hlo : lo1 = lo2 := le_antisymm ((f.le_iff _ _).mp (le_of_eq h.2.1.1)) ((f.le_iff _ _).mp (le_of_eq h.2.1.1.symm))
    have hhi : hi1 = hi2 := le_antisymm ((f.le_iff _ _).mp (le_of_eq h.2.1.2)) ((f.le_iff _ _).mp (le_of_eq h.2.1.2.symm))
    subst hlo; subst hhi; cases h.1; cases h.2.2; rfl
  have hm : (xs.extract z.start z.stop).map (Seg.mapEmb f) = z.cover.map (Seg.mapEmb f) ↔
      xs.extract z.start z.stop = z.cover := (List.map_injective_iff.mpr hinj).eq_iff
  unfold Center.thirdShapeAt
  simp only [hstart, hstop, hcov, list_extract_map, hm, List.getElem?_map]
  cases xs[k]? <;> cases xs[k + 1]? <;> try rfl
  simp only [Option.map_some]
  cases d <;> simp only [Center.leavesUp, Center.leavesDown, Center.thirdBuyEvent, Center.thirdSellEvent,
    strictAbove, strictBelow, hcore, Seg.mapEmb, mapBarEmb, emb_lt_iff]

private theorem departureIndex?_mapEmb (f : OrderEmb A B) (z : Center A) (d : Dir)
    (xs : List (Seg A)) :
    (mapCenterEmb f z).departureIndex? d (xs.map (Seg.mapEmb f)) = z.departureIndex? d xs := by
  have hstop : (mapCenterEmb f z).stop = z.stop := by simp [Center.stop, Center.cover, mapCenterEmb]
  have hstart : (mapCenterEmb f z).start = z.start := rfl
  have hsh : (mapCenterEmb f z).thirdShapeAt d (xs.map (Seg.mapEmb f)) = z.thirdShapeAt d xs :=
    funext (thirdShapeAt_mapEmb f z d xs)
  unfold Center.departureIndex? Center.thirdAt Center.firstShapeIndex?
  simp only [hstop, hstart, hsh]

private theorem earlyTimingPullback_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (s j : Nat) :
    earlyTimingPullback (xs.map (Seg.mapEmb f)) s j = earlyTimingPullback xs s j := by
  unfold earlyTimingPullback
  dsimp only
  rw [← List.map_take]
  congr 1; funext extra
  rw [window?_mapEmb]
  cases Center.window? (xs.take j) s (s + 3 + extra) with
  | none => rfl
  | some z =>
    simp only [Option.map_some, departureIndex?_mapEmb]
    cases (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
    | none => rfl
    | some k =>
      simp only [Option.bind_some, firstSeedFrom_mapEmb]
      cases firstSeedFrom (xs.take j) (k + 1) with
      | none => rfl
      | some n =>
        simp only [Option.any_some, window?_mapEmb]
        cases Center.window? (xs.take j) n j with
        | none => rfl
        | some next =>
          have hlen : (mapCenterEmb f next).cover.length = next.cover.length := by
            simp [Center.cover, mapCenterEmb]
          simp only [Option.map_some, Option.any_some, hlen, expandsWith_mapEmb]

private theorem evalSplitNineState_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (past : List Nat) (i : Nat) :
    evalSplitNineState (xs.map (Seg.mapEmb f)) past i = evalSplitNineState xs past i := by
  have hstep : ∀ st cur next,
      stepSplitNineState (xs.map (Seg.mapEmb f)) st cur next = stepSplitNineState xs st cur next := by
    intro st cur next
    unfold stepSplitNineState
    simp only [List.length_map]
    split
    · rfl
    · cases st <;> try rfl
      dsimp only
      rw [firstSeedFrom_mapEmb]
      cases firstSeedFrom xs cur with
      | none => rfl
      | some s =>
        simp only [window?_isSome_mapEmb, nineAt_mapEmb, extRun_mapEmb]
  have hwalk : ∀ st ms, walkSplitNineState (xs.map (Seg.mapEmb f)) st ms = walkSplitNineState xs st ms := by
    intro st ms
    induction ms generalizing st with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        unfold walkSplitNineState
        rw [hstep, ih]
  exact hwalk .fresh (past.reverse ++ [i])

private theorem splitNineClass_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (past : List Nat) (i j : Nat) :
    splitNineClass (xs.map (Seg.mapEmb f)) past i j = splitNineClass xs past i j := by
  unfold splitNineClass
  simp only [List.length_map]
  split
  · rfl
  · rw [evalSplitNineState_mapEmb]
    cases evalSplitNineState xs past i <;> try rfl
    dsimp only
    rw [firstSeedFrom_mapEmb]
    cases firstSeedFrom xs i with
    | none => rfl
    | some s =>
      dsimp only
      split
      · rfl
      · rw [nineAt_mapEmb, window?_isSome_mapEmb, earlyTimingPullback_mapEmb,
            list_extract_map, blockExtWithin_mapEmb]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · rw [window?_mapEmb, List.getElem?_map]
                cases Center.window? xs s j with
                | none => rfl
                | some z =>
                  cases xs[j]? with
                  | none => rfl
                  | some leave =>
                    simp only [Option.map_some, Center.extendsWith]
                    have hcore : (mapCenterEmb f z).core = mapBarEmb f z.core := by
                      simp only [Center.core, mapCenterEmb, seedBounds_mapEmb, mapBarEmb]
                    simp only [hcore, Seg.mapEmb, overlaps_mapEmb_iff]

/-- S2(4c)：五项接口律之 `orderInvariant`（严格保序换价不变性）。 -/
theorem splitNine_orderInvariant (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B)
    (past : List Nat) (i j : Nat) :
    splitNineRule.rank k (xs.map (Seg.mapEmb f)) past i j = splitNineRule.rank k xs past i j ∧
    splitNineRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = splitNineRule.confirmed k xs past i j := by
  have hsc : splitNineScore (xs.map (Seg.mapEmb f)) past i j = splitNineScore xs past i j := by
    unfold splitNineScore
    simp only [splitNineClass_mapEmb]
  refine ⟨hsc, ?_⟩
  unfold splitNineRule splitNineConfirmed
  simp only [hsc, evalSplitNineState_mapEmb, atCarryCap_mapEmb, splitNineClass_mapEmb]

end OrderInvariant

section MirrorInvariant

universe u
variable {A : Type u} [LinearOrder A]

private theorem seedBounds_dual (a b c : Seg A) :
    seedBounds (dualSeg a) (dualSeg b) (dualSeg c) =
      (OrderDual.toDual (seedBounds a b c).2, OrderDual.toDual (seedBounds a b c).1) := by
  simp only [seedBounds, dualSeg, dualBar, ← toDual_min, ← toDual_max]

private theorem overlaps_dual_iff (a b : Bar A) :
    overlaps (dualBar a) (dualBar b) ↔ overlaps a b := by
  simp only [overlaps, dualBar, ← toDual_min, ← toDual_max, OrderDual.toDual_le_toDual]

private theorem hullInterval_dual (a : Bar A) (bs : List (Bar A)) :
    hullInterval (dualBar a) (bs.map dualBar) = dualBar (hullInterval a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b tail ih =>
    simp only [List.map_cons, hullInterval, List.foldl_cons]
    have hstep :
        (⟨min (dualBar a).lo (dualBar b).lo, max (dualBar a).hi (dualBar b).hi,
          le_trans (min_le_left _ _) (le_trans (dualBar a).ordered (le_max_left _ _))⟩ : Bar (OrderDual A)) =
        dualBar ⟨min a.lo b.lo, max a.hi b.hi,
          le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩ := by
      simp only [dualBar, ← toDual_max, ← toDual_min]
    rw [hstep]
    exact ih _

private theorem coarsen_dual (xs : List (Seg A)) (i j : Nat) (dir : CoarseDirPolicy) :
    BlockRule.coarsen (xs.map dualSeg) i j dir =
      (BlockRule.coarsen xs i j dir).map dualSeg := by
  unfold BlockRule.coarsen
  simp only [List.length_map, list_extract_map]
  split
  · cases xs.extract i j with
    | nil => rfl
    | cons a tail =>
      simp only [List.map_cons, Option.map_some, dualSeg, CoarseDirPolicy.dirOf]
      congr 1
      have hmap : (tail.map dualSeg).map Seg.range = (tail.map Seg.range).map dualBar := by
        simp [List.map_map, Function.comp_def, dualSeg]
      have hsrc : ∀ (s0 : Span) (ts : List (Seg A)),
          (ts.map dualSeg).foldl (fun src s => src.join s.source) s0 =
            ts.foldl (fun src s => src.join s.source) s0 := by
        intro s0 ts
        induction ts generalizing s0 with
        | nil => rfl
        | cons t tl ih => simp [dualSeg, ih]
      simp only [hmap, hullInterval_dual, hsrc]
  · rfl

private theorem overlapsList_dual_iff (a : Bar A) (bs : List (Bar A)) :
    overlapsList (dualBar a) (bs.map dualBar) ↔ overlapsList a bs := by
  have hlo : ∀ (x : A) (l : List (Bar A)),
      (l.map dualBar).foldl (fun acc b => max acc b.lo) (OrderDual.toDual x) =
        OrderDual.toDual (l.foldl (fun acc b => min acc b.hi) x) := by
    intro x l
    induction l generalizing x with
    | nil => rfl
    | cons b tl ih => simp only [List.map_cons, List.foldl_cons, dualBar, ← toDual_min, ih]
  have hhi : ∀ (x : A) (l : List (Bar A)),
      (l.map dualBar).foldl (fun acc b => min acc b.hi) (OrderDual.toDual x) =
        OrderDual.toDual (l.foldl (fun acc b => max acc b.lo) x) := by
    intro x l
    induction l generalizing x with
    | nil => rfl
    | cons b tl ih => simp only [List.map_cons, List.foldl_cons, dualBar, ← toDual_max, ih]
  unfold overlapsList
  simp only [dualBar]
  rw [hlo, hhi, OrderDual.toDual_le_toDual]

private theorem window?_dual (xs : List (Seg A)) (i j : Nat) :
    Center.window? (xs.map dualSeg) i j = (Center.window? xs i j).map Center.dual := by
  unfold Center.window?
  simp only [List.length_map, list_extract_map]
  split
  · rfl
  · cases xs.extract i j with
    | nil => rfl
    | cons a r1 =>
      cases r1 with
      | nil => rfl
      | cons b r2 =>
        cases r2 with
        | nil => rfl
        | cons c tail =>
          simp only [List.map_cons]
          by_cases hs : (seedBounds a b c).1 ≤ (seedBounds a b c).2
          · have hs' : (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1 ≤
                (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2 := by
              simpa only [seedBounds_dual, OrderDual.toDual_le_toDual] using hs
            simp only [hs, hs', ↓reduceDIte]
            have hiff : (∀ s ∈ tail.map dualSeg,
                overlaps ⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                  (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, hs'⟩ s.range) ↔
                (∀ t ∈ tail, overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ t.range) := by
              have hcore : (⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                  (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, hs'⟩ : Bar (OrderDual A)) =
                  dualBar ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ := by
                simp only [seedBounds_dual, dualBar]
              constructor
              · intro h t ht
                have := h (dualSeg t) (List.mem_map_of_mem ht)
                rw [hcore] at this
                exact (overlaps_dual_iff _ _).mp this
              · intro h s hsm
                obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hsm
                rw [hcore]
                exact (overlaps_dual_iff _ _).mpr (h t ht)
            by_cases he : ∀ t ∈ tail, overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ t.range
            · have he' := hiff.mpr he
              split_ifs
              · rfl
              · contradiction
            · have he' : ¬ ∀ s ∈ tail.map dualSeg,
                  overlaps ⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                    (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, hs'⟩ s.range :=
                fun h => he (hiff.mp h)
              split_ifs
              · contradiction
              · rfl
          · have hs' : ¬ (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1 ≤
                (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2 := by
              simpa only [seedBounds_dual, OrderDual.toDual_le_toDual] using hs
            simp only [hs, hs', ↓reduceDIte]; rfl

private theorem window?_isSome_dual (xs : List (Seg A)) (i j : Nat) :
    (Center.window? (xs.map dualSeg) i j).isSome = (Center.window? xs i j).isSome := by
  rw [window?_dual, Option.isSome_map]

private theorem firstSeedFrom_dual (xs : List (Seg A)) (i : Nat) :
    firstSeedFrom (xs.map dualSeg) i = firstSeedFrom xs i := by
  unfold firstSeedFrom
  simp only [List.length_map, window?_isSome_dual]

private theorem nineAt_dual (xs : List (Seg A)) (s : Nat) :
    nineAt (xs.map dualSeg) s = nineAt xs s := by
  unfold nineAt
  dsimp only
  rw [window?_isSome_dual, coarsen_dual, coarsen_dual, coarsen_dual]
  cases BlockRule.coarsen xs s (s + 3) .firstSegment with
  | none => rfl
  | some g1 =>
    cases BlockRule.coarsen xs (s + 3) (s + 6) .firstSegment with
    | none => rfl
    | some g2 =>
      cases BlockRule.coarsen xs (s + 6) (s + 9) .firstSegment with
      | none => rfl
      | some g3 =>
        simp only [Option.map_some, dualSeg]
        have h := overlapsList_dual_iff g1.range [g2.range, g3.range]
        simp only [List.map_cons, List.map_nil] at h
        rw [decide_eq_decide.mpr h]

private theorem atCarryCap_dual (xs : List (Seg A)) (i j : Nat) :
    atCarryCap CarryNineParams.default (xs.map dualSeg) i j =
      atCarryCap CarryNineParams.default xs i j := by
  unfold atCarryCap carrySeed? carryStart CarryNineParams.default
  simp only [firstSeedFrom_dual, window?_isSome_dual]

private theorem extRun_dual (xs : List (Seg A)) (s : Nat) :
    extRun (xs.map dualSeg) s = extRun xs s := by
  unfold extRun
  rw [← List.map_drop]
  cases xs.drop s with
  | nil => rfl
  | cons a r1 =>
    cases r1 with
    | nil => rfl
    | cons b r2 =>
      cases r2 with
      | nil => rfl
      | cons c tail =>
        simp only [List.map_cons]
        by_cases hs : (seedBounds a b c).1 ≤ (seedBounds a b c).2
        · have hs' : (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1 ≤
              (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2 := by
            simpa only [seedBounds_dual, OrderDual.toDual_le_toDual] using hs
          simp only [hs, hs', ↓reduceDIte]
          congr 1
          have hcore : (⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
              (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, hs'⟩ : Bar (OrderDual A)) =
              dualBar ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ := by
            simp only [seedBounds_dual, dualBar]
          have htw : ∀ l : List (Seg A),
              ((l.map dualSeg).takeWhile (fun seg =>
                decide (overlaps ⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                  (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, hs'⟩ seg.range))).length =
              (l.takeWhile (fun seg =>
                decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ seg.range))).length := by
            intro l
            induction l with
            | nil => rfl
            | cons x tl ih =>
              simp only [List.map_cons, List.takeWhile_cons]
              have heq : decide (overlaps ⟨(seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1,
                  (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2, hs'⟩ (dualSeg x).range) =
                  decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ x.range) := by
                rw [hcore]
                simp [dualSeg, overlaps_dual_iff]
              rw [heq]
              cases decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ x.range) with
              | false => rfl
              | true => simp only [↓reduceIte, List.length_cons, ih]
          exact htw tail
        · have hs' : ¬ (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).1 ≤
              (seedBounds (dualSeg a) (dualSeg b) (dualSeg c)).2 := by
            simpa only [seedBounds_dual, OrderDual.toDual_le_toDual] using hs
          simp only [hs, hs', ↓reduceDIte]

private theorem blockExtWithin_dual (bound : Nat) (xs : List (Seg A)) :
    blockExtWithin bound (xs.map dualSeg) = blockExtWithin bound xs := by
  unfold blockExtWithin
  simp only [List.length_map, extRun_dual]

private def dualCoreHull (ch : CoreHull A) : CoreHull (OrderDual A) :=
  ⟨dualBar ch.core, dualBar ch.hull, ⟨ch.inside.2, ch.inside.1⟩⟩

private theorem zZone_dual (z : Center A) :
    z.dual.zZone = dualCoreHull z.zZone := by
  have hcover : z.dual.cover = z.cover.map dualSeg := rfl
  have hzsegs : z.dual.zSegs = z.zSegs.map dualSeg := by
    unfold Center.zSegs
    rw [hcover, List.filter_map]
    congr 1; congr 1; funext s
    have hflip : ∀ a b : Dir, (a.flip = b.flip) ↔ (a = b) := fun a b => by
      cases a <;> cases b <;> decide
    simp only [Function.comp_def, dualSeg, Center.dual, hflip]
  have hcore : z.dual.core = dualBar z.core := by
    simp only [Center.core, Center.dual, seedBounds_dual, dualBar]
  have hfold : ∀ (acc : CoreHull A) (l : List (Seg A)),
      (l.map dualSeg).foldl
        (fun x s => ⟨x.core,
          ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
            le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩)
        (dualCoreHull acc) =
      dualCoreHull (l.foldl
        (fun x s => ⟨x.core,
          ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
            le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩)
        acc) := by
    intro acc l
    induction l generalizing acc with
    | nil => rfl
    | cons s tl ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hstep :
          (⟨(dualCoreHull acc).core,
            ⟨min (dualCoreHull acc).hull.lo (dualSeg s).range.lo,
             max (dualCoreHull acc).hull.hi (dualSeg s).range.hi,
             le_trans (min_le_left _ _) (le_trans (dualCoreHull acc).hull.ordered (le_max_left _ _))⟩,
            le_trans (min_le_left _ _) (dualCoreHull acc).inside.1,
            le_trans (dualCoreHull acc).inside.2 (le_max_left _ _)⟩ : CoreHull (OrderDual A)) =
          dualCoreHull ⟨acc.core,
            ⟨min acc.hull.lo s.range.lo, max acc.hull.hi s.range.hi,
             le_trans (min_le_left _ _) (le_trans acc.hull.ordered (le_max_left _ _))⟩,
            le_trans (min_le_left _ _) acc.inside.1,
            le_trans acc.inside.2 (le_max_left _ _)⟩ := by
        simp only [dualCoreHull, dualSeg, dualBar, ← toDual_max, ← toDual_min]
      rw [hstep]
      exact ih _
  unfold Center.zZone
  rw [hzsegs]
  have hinit : (⟨z.dual.core, z.dual.core, le_refl _, le_refl _⟩ : CoreHull (OrderDual A)) =
      dualCoreHull ⟨z.core, z.core, le_refl _, le_refl _⟩ := by
    simp only [dualCoreHull, hcore]
  rw [hinit]
  exact hfold _ _

private theorem expandsWith_dual (z next : Center A) :
    expandsWith z.dual next.dual = expandsWith z next := by
  unfold expandsWith
  rw [zZone_dual, zZone_dual]
  unfold relPos gapUp gapDown dualCoreHull dualBar
  simp only [OrderDual.toDual_lt_toDual]
  by_cases h1 : z.zZone.hull.hi < next.zZone.hull.lo
  · have h2 : ¬ next.zZone.hull.hi < z.zZone.hull.lo := fun h =>
      not_lt_of_ge z.zZone.hull.ordered (lt_of_lt_of_le h1 (le_trans next.zZone.hull.ordered (le_of_lt h)))
    simp [h1, h2]
  · by_cases h2 : next.zZone.hull.hi < z.zZone.hull.lo
    · simp [h1, h2]
    · by_cases h3 : z.zZone.core.hi < next.zZone.core.lo
      · have h4 : ¬ next.zZone.core.hi < z.zZone.core.lo := fun h =>
          not_lt_of_ge z.zZone.core.ordered (lt_of_lt_of_le h3 (le_trans next.zZone.core.ordered (le_of_lt h)))
        simp [h1, h2, h3, h4]
      · by_cases h4 : next.zZone.core.hi < z.zZone.core.lo
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]

private theorem dualSeg_injective : Function.Injective (dualSeg (P := A)) := by
  intro s1 s2 h
  cases s1 with | mk d1 r1 sp1 =>
  cases s2 with | mk d2 r2 sp2 =>
  cases r1 with | mk lo1 hi1 o1 =>
  cases r2 with | mk lo2 hi2 o2 =>
  simp only [dualSeg, dualBar, Seg.mk.injEq] at h
  have hd : d1 = d2 := by cases d1 <;> cases d2 <;> simp [Dir.flip] at h <;> rfl
  subst hd
  have hlo : lo1 = lo2 := congrArg (fun b : Bar (OrderDual A) => OrderDual.ofDual b.hi) h.2.1
  have hhi : hi1 = hi2 := congrArg (fun b : Bar (OrderDual A) => OrderDual.ofDual b.lo) h.2.1
  subst hlo; subst hhi; cases h.2.2; rfl

private theorem thirdShapeAt_dual (z : Center A) (d : Dir) (xs : List (Seg A)) (k : Nat) :
    z.dual.thirdShapeAt d.flip (xs.map dualSeg) k = z.thirdShapeAt d xs k := by
  have hstop : z.dual.stop = z.stop := by simp [Center.stop, Center.cover, Center.dual]
  have hcov : z.dual.cover = z.cover.map dualSeg := rfl
  have hstart : z.dual.start = z.start := rfl
  have hcore : z.dual.core = dualBar z.core := by
    simp only [Center.core, Center.dual, seedBounds_dual, dualBar]
  have hm : (xs.extract z.start z.stop).map dualSeg = z.cover.map dualSeg ↔
      xs.extract z.start z.stop = z.cover := (List.map_injective_iff.mpr dualSeg_injective).eq_iff
  unfold Center.thirdShapeAt
  simp only [hstart, hstop, hcov, list_extract_map, hm, List.getElem?_map]
  cases xs[k]? <;> cases xs[k + 1]? <;> try rfl
  rename_i leave back
  simp only [Option.map_some]
  have hfu : ∀ x : Dir, (x.flip = .up) ↔ (x = .down) := fun x => by cases x <;> decide
  have hfd : ∀ x : Dir, (x.flip = .down) ↔ (x = .up) := fun x => by cases x <;> decide
  cases d
  · change (decide (xs.extract z.start z.stop = z.cover) &&
      ((k + 1 == z.stop || k == z.stop && decide (z.dual.leavesDown (dualSeg leave))) &&
        decide (z.dual.thirdSellEvent (dualSeg leave) (dualSeg back)))) = _
    simp only [Center.leavesUp, Center.leavesDown, Center.thirdBuyEvent, Center.thirdSellEvent,
      strictAbove, strictBelow, hcore, dualSeg, dualBar, OrderDual.toDual_lt_toDual, hfu]
  · change (decide (xs.extract z.start z.stop = z.cover) &&
      ((k + 1 == z.stop || k == z.stop && decide (z.dual.leavesUp (dualSeg leave))) &&
        decide (z.dual.thirdBuyEvent (dualSeg leave) (dualSeg back)))) = _
    simp only [Center.leavesUp, Center.leavesDown, Center.thirdBuyEvent, Center.thirdSellEvent,
      strictAbove, strictBelow, hcore, dualSeg, dualBar, OrderDual.toDual_lt_toDual, hfd]

private theorem departureIndex?_dual (z : Center A) (d : Dir) (xs : List (Seg A)) :
    z.dual.departureIndex? d.flip (xs.map dualSeg) = z.departureIndex? d xs := by
  have hstop : z.dual.stop = z.stop := by simp [Center.stop, Center.cover, Center.dual]
  have hstart : z.dual.start = z.start := rfl
  have hsh : z.dual.thirdShapeAt d.flip (xs.map dualSeg) = z.thirdShapeAt d xs :=
    funext (thirdShapeAt_dual z d xs)
  unfold Center.departureIndex? Center.thirdAt Center.firstShapeIndex?
  simp only [hstop, hstart, hsh]

private theorem departureIndex_up_down_disjoint (z : Center A) (xs : List (Seg A)) {k1 k2 : Nat}
    (hu : z.departureIndex? .up xs = some k1) (hd : z.departureIndex? .down xs = some k2) : False := by
  have htu : z.thirdAt .up xs k1 = true := List.find?_some (by unfold Center.departureIndex? at hu; exact hu)
  have htd : z.thirdAt .down xs k2 = true := List.find?_some (by unfold Center.departureIndex? at hd; exact hd)
  have hmem1 : k1 ∈ [z.stop - 1, z.stop] := List.mem_of_find?_eq_some (by unfold Center.departureIndex? at hu; exact hu)
  have hmem2 : k2 ∈ [z.stop - 1, z.stop] := List.mem_of_find?_eq_some (by unfold Center.departureIndex? at hd; exact hd)
  have hsh1 : z.thirdShapeAt .up xs k1 = true := by
    unfold Center.thirdAt Center.firstShapeIndex? at htu
    exact List.find?_some (beq_iff_eq.mp (Bool.and_eq_true_iff.mp htu).2)
  have hsh2 : z.thirdShapeAt .down xs k2 = true := by
    unfold Center.thirdAt Center.firstShapeIndex? at htd
    exact List.find?_some (beq_iff_eq.mp (Bool.and_eq_true_iff.mp htd).2)
  have unpackUp : ∀ k, z.thirdShapeAt .up xs k = true →
      ∃ leave back, xs[k]? = some leave ∧ xs[k + 1]? = some back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesUp leave)) ∧
        back.dir = .down ∧ z.leavesUp back := by
    intro k h
    unfold Center.thirdShapeAt at h
    have h2 := (Bool.and_eq_true_iff.mp h).2
    cases hl : xs[k]? with
    | none => simp [hl] at h2
    | some leave =>
      cases hb : xs[k + 1]? with
      | none => simp [hl, hb] at h2
      | some back =>
        have h2' : (((k + 1 == z.stop) || ((k == z.stop) && decide (z.leavesUp leave))) &&
            decide (z.thirdBuyEvent leave back)) = true := by simpa only [hl, hb] using h2
        obtain ⟨hp, hev⟩ := Bool.and_eq_true_iff.mp h2'
        have hev' := of_decide_eq_true hev
        refine ⟨leave, back, rfl, rfl, ?_, hev'.2.1, hev'.2.2⟩
        rcases Bool.or_eq_true_iff.mp hp with ha | hb'
        · exact Or.inl (beq_iff_eq.mp ha)
        · obtain ⟨hke, hlu⟩ := Bool.and_eq_true_iff.mp hb'
          exact Or.inr ⟨beq_iff_eq.mp hke, of_decide_eq_true hlu⟩
  have unpackDown : ∀ k, z.thirdShapeAt .down xs k = true →
      ∃ leave back, xs[k]? = some leave ∧ xs[k + 1]? = some back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesDown leave)) ∧
        back.dir = .up ∧ z.leavesDown back := by
    intro k h
    unfold Center.thirdShapeAt at h
    have h2 := (Bool.and_eq_true_iff.mp h).2
    cases hl : xs[k]? with
    | none => simp [hl] at h2
    | some leave =>
      cases hb : xs[k + 1]? with
      | none => simp [hl, hb] at h2
      | some back =>
        have h2' : (((k + 1 == z.stop) || ((k == z.stop) && decide (z.leavesDown leave))) &&
            decide (z.thirdSellEvent leave back)) = true := by simpa only [hl, hb] using h2
        obtain ⟨hp, hev⟩ := Bool.and_eq_true_iff.mp h2'
        have hev' := of_decide_eq_true hev
        refine ⟨leave, back, rfl, rfl, ?_, hev'.2.1, hev'.2.2⟩
        rcases Bool.or_eq_true_iff.mp hp with ha | hb'
        · exact Or.inl (beq_iff_eq.mp ha)
        · obtain ⟨hke, hld⟩ := Bool.and_eq_true_iff.mp hb'
          exact Or.inr ⟨beq_iff_eq.mp hke, of_decide_eq_true hld⟩
  obtain ⟨lu, bu, hlu, hbu, hpu, hdiru, hlu_b⟩ := unpackUp k1 hsh1
  obtain ⟨ld, bd, hld, hbd, hpd, hdird, hld_b⟩ := unpackDown k2 hsh2
  have hstop_pos : 1 ≤ z.stop := by simp [Center.stop, Center.cover]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
  rcases hmem1 with rfl | rfl <;> rcases hmem2 with h2 | h2
  · rw [h2, hbu] at hbd
    have hbe := Option.some.inj hbd
    rw [← hbe, hdiru] at hdird; contradiction
  · subst h2
    have hidx : z.stop - 1 + 1 = z.stop := by omega
    rw [hidx] at hbu
    rw [hbu] at hld
    have heq := Option.some.inj hld
    rcases hpd with hbad | ⟨_, hdown⟩
    · omega
    · rw [← heq] at hdown
      have hcontra : z.core.hi < z.core.lo := lt_trans hlu_b (lt_of_le_of_lt bu.range.ordered hdown)
      exact not_lt_of_ge z.core.ordered hcontra
  · subst h2
    have hidx : z.stop - 1 + 1 = z.stop := by omega
    rw [hidx] at hbd
    rw [hbd] at hlu
    have heq := Option.some.inj hlu
    rcases hpu with hbad | ⟨_, hup⟩
    · omega
    · rw [← heq] at hup
      have hcontra : z.core.hi < z.core.lo := lt_trans hup (lt_of_le_of_lt bd.range.ordered hld_b)
      exact not_lt_of_ge z.core.ordered hcontra
  · subst h2
    rw [hbu] at hbd
    have hbe := Option.some.inj hbd
    rw [← hbe, hdiru] at hdird; contradiction

private theorem earlyTimingPullback_dual (xs : List (Seg A)) (s j : Nat) :
    earlyTimingPullback (xs.map dualSeg) s j = earlyTimingPullback xs s j := by
  unfold earlyTimingPullback
  dsimp only
  rw [← List.map_take]
  congr 1; funext extra
  rw [window?_dual]
  cases Center.window? (xs.take j) s (s + 3 + extra) with
  | none => rfl
  | some z =>
    simp only [Option.map_some]
    have hdep_eq :
        (z.dual.departureIndex? .up (xs.take j |>.map dualSeg) <|>
          z.dual.departureIndex? .down (xs.take j |>.map dualSeg)) =
        (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) := by
      have h1 : z.dual.departureIndex? .up ((xs.take j).map dualSeg) = z.departureIndex? .down (xs.take j) :=
        departureIndex?_dual z .down (xs.take j)
      have h2 : z.dual.departureIndex? .down ((xs.take j).map dualSeg) = z.departureIndex? .up (xs.take j) :=
        departureIndex?_dual z .up (xs.take j)
      rw [h1, h2]
      cases hu : z.departureIndex? .up (xs.take j) with
      | none => cases hd : z.departureIndex? .down (xs.take j) <;> rfl
      | some k1 =>
        cases hd : z.departureIndex? .down (xs.take j) with
        | none => rfl
        | some k2 => exact (departureIndex_up_down_disjoint z (xs.take j) hu hd).elim
    rw [hdep_eq]
    cases (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
    | none => rfl
    | some k =>
      simp only [Option.bind_some, firstSeedFrom_dual]
      cases firstSeedFrom (xs.take j) (k + 1) with
      | none => rfl
      | some n =>
        simp only [Option.any_some, window?_dual]
        cases Center.window? (xs.take j) n j with
        | none => rfl
        | some next =>
          have hlen : next.dual.cover.length = next.cover.length := by
            simp [Center.cover, Center.dual]
          simp only [Option.map_some, Option.any_some, hlen, expandsWith_dual]

private theorem evalSplitNineState_dual (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    evalSplitNineState (xs.map dualSeg) past i = evalSplitNineState xs past i := by
  have hstep : ∀ st cur next,
      stepSplitNineState (xs.map dualSeg) st cur next = stepSplitNineState xs st cur next := by
    intro st cur next
    unfold stepSplitNineState
    simp only [List.length_map]
    split
    · rfl
    · cases st <;> try rfl
      dsimp only
      rw [firstSeedFrom_dual]
      cases firstSeedFrom xs cur with
      | none => rfl
      | some s =>
        simp only [window?_isSome_dual, nineAt_dual, extRun_dual]
  have hwalk : ∀ st ms, walkSplitNineState (xs.map dualSeg) st ms = walkSplitNineState xs st ms := by
    intro st ms
    induction ms generalizing st with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        unfold walkSplitNineState
        rw [hstep, ih]
  exact hwalk .fresh (past.reverse ++ [i])

private theorem splitNineClass_dual (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    splitNineClass (xs.map dualSeg) past i j = splitNineClass xs past i j := by
  unfold splitNineClass
  simp only [List.length_map]
  split
  · rfl
  · rw [evalSplitNineState_dual]
    cases evalSplitNineState xs past i <;> try rfl
    dsimp only
    rw [firstSeedFrom_dual]
    cases firstSeedFrom xs i with
    | none => rfl
    | some s =>
      dsimp only
      split
      · rfl
      · rw [nineAt_dual, window?_isSome_dual, earlyTimingPullback_dual,
            list_extract_map, blockExtWithin_dual]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · rw [window?_dual, List.getElem?_map]
                cases Center.window? xs s j with
                | none => rfl
                | some z =>
                  cases xs[j]? with
                  | none => rfl
                  | some leave =>
                    simp only [Option.map_some, Center.extendsWith]
                    have hcore : z.dual.core = dualBar z.core := by
                      simp only [Center.core, Center.dual, seedBounds_dual, dualBar]
                    simp only [hcore, dualSeg, overlaps_dual_iff]

/-- S2(4d)：五项接口律之 `mirrorInvariant`（多空序对偶镜像不变性）。 -/
theorem splitNine_mirrorInvariant (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    splitNineRule.rank k (xs.map dualSeg) past i j = splitNineRule.rank k xs past i j ∧
    splitNineRule.confirmed k (xs.map dualSeg) past i j = splitNineRule.confirmed k xs past i j := by
  have hsc : splitNineScore (xs.map dualSeg) past i j = splitNineScore xs past i j := by
    unfold splitNineScore
    simp only [splitNineClass_dual]
  refine ⟨hsc, ?_⟩
  unfold splitNineRule splitNineConfirmed
  simp only [hsc, evalSplitNineState_dual, atCarryCap_dual, splitNineClass_dual]

end MirrorInvariant

section SummaryAndWitnesses

universe u

/-- S2 汇总定理：`splitNineRule` 满足五项 `InterfaceLaws` 中除 `seeded` 之外的全部四项
    （`contracts`、`orderInvariant`、`mirrorInvariant`、`stable`）；`seeded` 项已在
    `SplitNine.lean` 的 `splitNine_seeded_false_witness` 与 `splitNine_not_interfaceLaws` 中证伪。 -/
theorem splitNine_four_interface_laws {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (xs ys : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    let score := splitNineRule.rank k xs past i j
    let confirmed := splitNineRule.confirmed k xs past i j
    (!score.isSome || decide (i < j ∧ j ≤ xs.length)) = true ∧
    (splitNineRule.rank k (xs.map (Seg.mapEmb f)) past i j = score ∧
     splitNineRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = confirmed) ∧
    (splitNineRule.rank k (xs.map dualSeg) past i j = score ∧
     splitNineRule.confirmed k (xs.map dualSeg) past i j = confirmed) ∧
    (!confirmed || !(xs.isPrefixOf ys) ||
      (score.isSome && splitNineRule.preferred k xs past i j &&
       decide (splitNineRule.rank k ys past i j = score) &&
       splitNineRule.preferred k ys past i j &&
       splitNineRule.confirmed k ys past i j)) = true :=
  ⟨splitNine_contracts k xs past i j,
   splitNine_orderInvariant k xs f past i j,
   splitNine_mirrorInvariant k xs past i j,
   splitNine_stable k xs ys past i j⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- 13 段深度 2 见证（价位 `0..5`，`depth2Witness13 = [0,1,0,1,0,1,0,1,0,5,4,5,2,3]`）：
    `splitNineRule` 达到深度 2 `[[0,3,6,9,12], [0,9]]`，L0 经 `collapseNineSplits` 合并后恰为
    `carryDef` 的 `[0,9,12]`，但整塔因 L1 新闭合出 `[0,9]` 而多出第 1 层。 -/
theorem splitNine_depth2_witness_13 :
    evalTower splitNineRule depth2Witness13.val =
      ([[0, 3, 6, 9, 12], [0, 9]], [[(0, 1), (0, 1), (0, 5), (2, 5)], [(0, 5)]], false) ∧
    evalTower carryDef depth2Witness13.val =
      ([[0, 9, 12]], [[(0, 5), (2, 5)]], false) ∧
    collapseNineSplits depth2Witness13.val.items [0, 3, 6, 9, 12] = [0, 9, 12] := by
  refine ⟨rfl, rfl, ?_⟩
  rw [collapseNineSplits.eq_def]
  have h1 : firstSeedFrom depth2Witness13.val.items 0 = some 0 := rfl
  have h2 : nineAt depth2Witness13.val.items 0 = true := rfl
  simp only [h1, h2, Nat.zero_add, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [collapseNineSplits.eq_def]
  have h3 : firstSeedFrom depth2Witness13.val.items 9 = some 9 := rfl
  have h4 : nineAt depth2Witness13.val.items 9 = false := rfl
  simp only [h3, h4, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [collapseNineSplits.eq_def]

/-- 非共端 `AltSeq Nat` 见证：在无共端约束的一般段列上，连九段三分的**中间块** `[3, 6)` 也可不成核
    （三段 `[0,1]`、`[9,10]`、`[5,6]` 各自触核 `[0,10]`，三凸包皆为 `[0,10]` 有公共交，但三段自身无公共交）。 -/
def nonZigzagMidUnseededItems : List (Seg Nat) :=
  [ ⟨.up,   ⟨0, 10, by omega⟩, ⟨0, 1, by omega⟩⟩
  , ⟨.down, ⟨0, 10, by omega⟩, ⟨1, 2, by omega⟩⟩
  , ⟨.up,   ⟨0, 10, by omega⟩, ⟨2, 3, by omega⟩⟩
  , ⟨.down, ⟨0, 1, by omega⟩,  ⟨3, 4, by omega⟩⟩
  , ⟨.up,   ⟨9, 10, by omega⟩, ⟨4, 5, by omega⟩⟩
  , ⟨.down, ⟨5, 6, by omega⟩,  ⟨5, 6, by omega⟩⟩
  , ⟨.up,   ⟨0, 10, by omega⟩, ⟨6, 7, by omega⟩⟩
  , ⟨.down, ⟨0, 10, by omega⟩, ⟨7, 8, by omega⟩⟩
  , ⟨.up,   ⟨0, 10, by omega⟩, ⟨8, 9, by omega⟩⟩ ]

def nonZigzagMidUnseeded : AltSeq Nat :=
  ⟨nonZigzagMidUnseededItems, by decide⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem splitNine_nonZigzag_mid_unseeded_witness :
    nineAt nonZigzagMidUnseeded.items 0 = true ∧
    Center.CanSeedCenter nonZigzagMidUnseeded.items 3 = false ∧
    evalTower splitNineRule nonZigzagMidUnseeded =
      ([[0, 3, 6, 9]], [[(0, 10), (0, 10), (0, 10)]], false) ∧
    splitNineRule.rank 0 nonZigzagMidUnseeded.items [0] 3 6 = some 2 ∧
    checkStageInterfaceLaws splitNineRule 0 nonZigzagMidUnseeded.items nonZigzagMidUnseeded.items
      ⟨id, fun _ _ => Iff.rfl⟩ [0] 3 6 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end SummaryAndWitnesses

end ChanExplore.SplitNine
