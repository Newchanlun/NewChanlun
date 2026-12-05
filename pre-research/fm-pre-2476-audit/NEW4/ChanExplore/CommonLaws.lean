import ChanExplore.SplitNineLaws

namespace ChanExplore.CommonLaws

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open ChanExplore.Nine ChanExplore.Regroup ChanExplore.SplitNine PreTower PreTower.TopZero

/-!
# 公共性质引理库与现行默认规则 `carryNineRule CarryNineParams.default` 完整 `InterfaceLaws` 证明

本文件提供：
1. 严格保序嵌入（`OrderEmb`）与多空序对偶（`dualSeg`）对中枢、九段条件、途径二等基础原语的不变性公开引理；
2. 前缀延拓（`isPrefixOf`）对首核、延伸窗口、途径二与延伸长度的公开引理；
3. 现行默认规则 `carryNineRule CarryNineParams.default` 满足全部五项 `InterfaceLaws` 的完整证明。
-/

section OrderEmbPublic

universe u
variable {A B : Type u} [LinearOrder A] [LinearOrder B]

theorem emb_lt_iff (f : OrderEmb A B) (x y : A) :
    f.apply x < f.apply y ↔ x < y := by
  simp only [lt_iff_le_not_ge, f.le_iff]

theorem emb_max (f : OrderEmb A B) (x y : A) :
    f.apply (max x y) = max (f.apply x) (f.apply y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right ((f.le_iff x y).mpr h)]
  · rw [max_eq_left h, max_eq_left ((f.le_iff y x).mpr h)]

theorem emb_min (f : OrderEmb A B) (x y : A) :
    f.apply (min x y) = min (f.apply x) (f.apply y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left ((f.le_iff x y).mpr h)]
  · rw [min_eq_right h, min_eq_right ((f.le_iff y x).mpr h)]

theorem seedBounds_mapEmb (f : OrderEmb A B) (a b c : Seg A) :
    seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f) =
      (f.apply (seedBounds a b c).1, f.apply (seedBounds a b c).2) := by
  simp only [seedBounds, Seg.mapEmb, mapBarEmb, emb_max, emb_min]

theorem overlaps_mapEmb_iff (f : OrderEmb A B) (a b : Bar A) :
    overlaps (mapBarEmb f a) (mapBarEmb f b) ↔ overlaps a b := by
  simp only [overlaps, mapBarEmb, ← emb_max, ← emb_min, f.le_iff]

theorem hullInterval_mapEmb (f : OrderEmb A B) (a : Bar A) (bs : List (Bar A)) :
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

theorem list_extract_map {α β : Type _} (g : α → β) (xs : List α) (i j : Nat) :
    (xs.map g).extract i j = (xs.extract i j).map g := by
  simp [List.extract, List.map_take, List.map_drop]

theorem coarsen_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i j : Nat)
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

theorem overlapsList_mapEmb_iff (f : OrderEmb A B) (a : Bar A) (bs : List (Bar A)) :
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

theorem canSeedCenter_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (k : Nat) :
    Center.CanSeedCenter (xs.map (Seg.mapEmb f)) k = Center.CanSeedCenter xs k := by
  unfold Center.CanSeedCenter
  simp only [List.getElem?_map]
  cases xs[k]? <;> cases xs[k + 1]? <;> cases xs[k + 2]? <;> try rfl
  simp only [Option.map_some, seedBounds_mapEmb, f.le_iff]

theorem hasSeedIn_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (l r : Nat) :
    hasSeedIn (xs.map (Seg.mapEmb f)) l r = hasSeedIn xs l r := by
  unfold hasSeedIn
  simp only [canSeedCenter_mapEmb]

theorem triHullsOverlap_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i a b c : Nat) :
    triHullsOverlap (xs.map (Seg.mapEmb f)) i a b c = triHullsOverlap xs i a b c := by
  unfold triHullsOverlap
  dsimp only
  rw [coarsen_mapEmb, coarsen_mapEmb, coarsen_mapEmb]
  cases BlockRule.coarsen xs i (i + a) .firstSegment with
  | none => rfl
  | some g1 =>
    cases BlockRule.coarsen xs (i + a) (i + a + b) .firstSegment with
    | none => rfl
    | some g2 =>
      cases BlockRule.coarsen xs (i + a + b) (i + a + b + c) .firstSegment with
      | none => rfl
      | some g3 =>
        simp only [Option.map_some, Seg.mapEmb]
        have h := overlapsList_mapEmb_iff f g1.range [g2.range, g3.range]
        simp only [List.map_cons, List.map_nil] at h
        exact decide_eq_decide.mpr h

def mapCenterEmb (f : OrderEmb A B) (z : Center A) : Center B :=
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

theorem window?_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i j : Nat) :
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
              have hcore : (⟨(seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).1,
                  (seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f)).2, hs'⟩ : Bar B) =
                  mapBarEmb f ⟨(seedBounds a b c).1, (seedBounds a b c).2, hs⟩ := by
                simp only [seedBounds_mapEmb, mapBarEmb]
              constructor
              · intro h t ht
                have := h (t.mapEmb f) (List.mem_map_of_mem ht)
                rw [hcore] at this
                exact (overlaps_mapEmb_iff f _ _).mp this
              · intro h s hsm
                obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hsm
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

theorem window?_isSome_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i j : Nat) :
    (Center.window? (xs.map (Seg.mapEmb f)) i j).isSome = (Center.window? xs i j).isSome := by
  rw [window?_mapEmb, Option.isSome_map]

theorem firstSeedFrom_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i : Nat) :
    firstSeedFrom (xs.map (Seg.mapEmb f)) i = firstSeedFrom xs i := by
  unfold firstSeedFrom
  simp only [List.length_map, window?_isSome_mapEmb]

theorem nineAt_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (s : Nat) :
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

theorem atCarryCap_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i j : Nat) :
    atCarryCap CarryNineParams.default (xs.map (Seg.mapEmb f)) i j =
      atCarryCap CarryNineParams.default xs i j := by
  unfold atCarryCap carrySeed? carryStart CarryNineParams.default
  simp only [firstSeedFrom_mapEmb, window?_isSome_mapEmb]

theorem extRun_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (s : Nat) :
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

theorem blockExtWithin_mapEmb (f : OrderEmb A B) (bound : Nat) (xs : List (Seg A)) :
    blockExtWithin bound (xs.map (Seg.mapEmb f)) = blockExtWithin bound xs := by
  unfold blockExtWithin
  simp only [List.length_map, extRun_mapEmb]

def mapCoreHullEmb (f : OrderEmb A B) (ch : CoreHull A) : CoreHull B :=
  ⟨mapBarEmb f ch.core, mapBarEmb f ch.hull,
   ⟨(f.le_iff _ _).mpr ch.inside.1, (f.le_iff _ _).mpr ch.inside.2⟩⟩

theorem relPos_mapEmb (f : OrderEmb A B) (a b : CoreHull A) :
    relPos (mapCoreHullEmb f a) (mapCoreHullEmb f b) = relPos a b := by
  unfold relPos gapDown gapUp mapCoreHullEmb mapBarEmb
  simp only [emb_lt_iff]

theorem zZone_mapEmb (f : OrderEmb A B) (z : Center A) :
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

theorem expandsWith_mapEmb (f : OrderEmb A B) (z next : Center A) :
    expandsWith (mapCenterEmb f z) (mapCenterEmb f next) = expandsWith z next := by
  unfold expandsWith
  rw [zZone_mapEmb, zZone_mapEmb, relPos_mapEmb]

theorem thirdShapeAt_mapEmb (f : OrderEmb A B) (z : Center A) (d : Dir)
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

theorem departureIndex?_mapEmb (f : OrderEmb A B) (z : Center A) (d : Dir)
    (xs : List (Seg A)) :
    (mapCenterEmb f z).departureIndex? d (xs.map (Seg.mapEmb f)) = z.departureIndex? d xs := by
  have hstop : (mapCenterEmb f z).stop = z.stop := by simp [Center.stop, Center.cover, mapCenterEmb]
  have hstart : (mapCenterEmb f z).start = z.start := rfl
  have hsh : (mapCenterEmb f z).thirdShapeAt d (xs.map (Seg.mapEmb f)) = z.thirdShapeAt d xs :=
    funext (thirdShapeAt_mapEmb f z d xs)
  unfold Center.departureIndex? Center.thirdAt Center.firstShapeIndex?
  simp only [hstop, hstart, hsh]

theorem earlyTimingPullback_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (s j : Nat) :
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

end OrderEmbPublic

section MirrorPublic

universe u
variable {A : Type u} [LinearOrder A]

theorem seedBounds_dual (a b c : Seg A) :
    seedBounds (dualSeg a) (dualSeg b) (dualSeg c) =
      (OrderDual.toDual (seedBounds a b c).2, OrderDual.toDual (seedBounds a b c).1) := by
  simp only [seedBounds, dualSeg, dualBar, ← toDual_min, ← toDual_max]

theorem overlaps_dual_iff (a b : Bar A) :
    overlaps (dualBar a) (dualBar b) ↔ overlaps a b := by
  simp only [overlaps, dualBar, ← toDual_min, ← toDual_max, OrderDual.toDual_le_toDual]

theorem hullInterval_dual (a : Bar A) (bs : List (Bar A)) :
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

theorem coarsen_dual (xs : List (Seg A)) (i j : Nat) (dir : CoarseDirPolicy) :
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

theorem overlapsList_dual_iff (a : Bar A) (bs : List (Bar A)) :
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

theorem canSeedCenter_dual (xs : List (Seg A)) (k : Nat) :
    Center.CanSeedCenter (xs.map dualSeg) k = Center.CanSeedCenter xs k := by
  unfold Center.CanSeedCenter
  simp only [List.getElem?_map]
  cases xs[k]? <;> cases xs[k + 1]? <;> cases xs[k + 2]? <;>
    simp [seedBounds_dual, OrderDual.toDual_le_toDual]

theorem hasSeedIn_dual (xs : List (Seg A)) (l r : Nat) :
    hasSeedIn (xs.map dualSeg) l r = hasSeedIn xs l r := by
  unfold hasSeedIn
  simp only [canSeedCenter_dual]

theorem triHullsOverlap_dual (xs : List (Seg A)) (i a b c : Nat) :
    triHullsOverlap (xs.map dualSeg) i a b c = triHullsOverlap xs i a b c := by
  unfold triHullsOverlap
  dsimp only
  rw [coarsen_dual, coarsen_dual, coarsen_dual]
  cases BlockRule.coarsen xs i (i + a) .firstSegment with
  | none => rfl
  | some g1 =>
    cases BlockRule.coarsen xs (i + a) (i + a + b) .firstSegment with
    | none => rfl
    | some g2 =>
      cases BlockRule.coarsen xs (i + a + b) (i + a + b + c) .firstSegment with
      | none => rfl
      | some g3 =>
        simp only [Option.map_some, dualSeg]
        have h := overlapsList_dual_iff g1.range [g2.range, g3.range]
        simp only [List.map_cons, List.map_nil] at h
        exact decide_eq_decide.mpr h

theorem window?_dual (xs : List (Seg A)) (i j : Nat) :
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

theorem window?_isSome_dual (xs : List (Seg A)) (i j : Nat) :
    (Center.window? (xs.map dualSeg) i j).isSome = (Center.window? xs i j).isSome := by
  rw [window?_dual, Option.isSome_map]

theorem firstSeedFrom_dual (xs : List (Seg A)) (i : Nat) :
    firstSeedFrom (xs.map dualSeg) i = firstSeedFrom xs i := by
  unfold firstSeedFrom
  simp only [List.length_map, window?_isSome_dual]

theorem nineAt_dual (xs : List (Seg A)) (s : Nat) :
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

theorem atCarryCap_dual (xs : List (Seg A)) (i j : Nat) :
    atCarryCap CarryNineParams.default (xs.map dualSeg) i j =
      atCarryCap CarryNineParams.default xs i j := by
  unfold atCarryCap carrySeed? carryStart CarryNineParams.default
  simp only [firstSeedFrom_dual, window?_isSome_dual]

theorem extRun_dual (xs : List (Seg A)) (s : Nat) :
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

theorem blockExtWithin_dual (bound : Nat) (xs : List (Seg A)) :
    blockExtWithin bound (xs.map dualSeg) = blockExtWithin bound xs := by
  unfold blockExtWithin
  simp only [List.length_map, extRun_dual]

def dualCoreHull (ch : CoreHull A) : CoreHull (OrderDual A) :=
  ⟨dualBar ch.core, dualBar ch.hull, ⟨ch.inside.2, ch.inside.1⟩⟩

theorem zZone_dual (z : Center A) :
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

theorem expandsWith_dual (z next : Center A) :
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
      · by_cases h4 : next.zZone.core.hi < z.zZone.core.lo <;> simp [h1, h2, h3, h4]

theorem dualSeg_injective : Function.Injective (dualSeg (P := A)) := by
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

theorem thirdShapeAt_dual (z : Center A) (d : Dir) (xs : List (Seg A)) (k : Nat) :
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

theorem departureIndex?_dual (z : Center A) (d : Dir) (xs : List (Seg A)) :
    z.dual.departureIndex? d.flip (xs.map dualSeg) = z.departureIndex? d xs := by
  have hstop : z.dual.stop = z.stop := by simp [Center.stop, Center.cover, Center.dual]
  have hstart : z.dual.start = z.start := rfl
  have hsh : z.dual.thirdShapeAt d.flip (xs.map dualSeg) = z.thirdShapeAt d xs :=
    funext (thirdShapeAt_dual z d xs)
  unfold Center.departureIndex? Center.thirdAt Center.firstShapeIndex?
  simp only [hstop, hstart, hsh]

theorem departureIndex_up_down_disjoint (z : Center A) (xs : List (Seg A)) {k1 k2 : Nat}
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
      exact not_lt_of_ge z.core.ordered (lt_trans hlu_b (lt_of_le_of_lt bu.range.ordered hdown))
  · subst h2
    have hidx : z.stop - 1 + 1 = z.stop := by omega
    rw [hidx] at hbd
    rw [hbd] at hlu
    have heq := Option.some.inj hlu
    rcases hpu with hbad | ⟨_, hup⟩
    · omega
    · rw [← heq] at hup
      exact not_lt_of_ge z.core.ordered (lt_trans hup (lt_of_le_of_lt bd.range.ordered hld_b))
  · subst h2
    rw [hbu] at hbd
    have hbe := Option.some.inj hbd
    rw [← hbe, hdiru] at hdird; contradiction

theorem earlyTimingPullback_dual (xs : List (Seg A)) (s j : Nat) :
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

end MirrorPublic

section PrefixPublic

universe u
variable {P : Type u} [LinearOrder P]

theorem firstSeed_ge_pub {xs : List (Seg P)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) : i ≤ s := by
  obtain ⟨a, _, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  omega

theorem firstSeedFrom_window_pub {xs : List (Seg P)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) : (Center.window? xs s (s + 3)).isSome = true :=
  List.find?_some (p := fun n => (Center.window? xs n (n + 3)).isSome) h

theorem firstSeedFrom_canSeed_pub {xs : List (Seg P)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) : Center.CanSeedCenter xs s = true := by
  have hw := firstSeedFrom_window_pub h
  obtain ⟨_, hlen, hseed, _⟩ := (window?_some_iff_bounds xs s (s + 3)).mp hw
  unfold Center.CanSeedCenter
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]
  exact decide_eq_true hseed

theorem window_start_pub {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : Center.window? xs i j = some z) : z.start = i := by
  unfold Center.window? at h
  repeat' (first | split at h | contradiction)
  simp at h
  subst z
  rfl

theorem length_le_of_prefix_pub {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true) :
    xs.length ≤ ys.length :=
  (List.isPrefixOf_iff_prefix.mp hp).length_le

theorem extract_of_prefix_pub {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {l r : Nat} (hr : r ≤ xs.length) :
    ys.extract l r = xs.extract l r := by
  obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  simp only [List.extract]
  by_cases hl : l ≤ xs.length
  · rw [List.drop_append_of_le_length hl, List.take_append_of_le_length (by simp; omega)]
  · have hrl : r - l = 0 := by omega
    simp [hrl]

theorem getElem?_of_prefix_pub {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {k : Nat} (hk : k < xs.length) :
    ys[k]? = xs[k]? := by
  obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  exact List.getElem?_append_left hk

theorem canSeedCenter_of_prefix_pub {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {k : Nat} (hk : k + 3 ≤ xs.length) :
    Center.CanSeedCenter ys k = Center.CanSeedCenter xs k := by
  unfold Center.CanSeedCenter
  rw [getElem?_of_prefix_pub hp (by omega), getElem?_of_prefix_pub hp (by omega),
      getElem?_of_prefix_pub hp (by omega)]

theorem window?_of_prefix_pub {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i j : Nat} (hj : j ≤ xs.length) :
    Center.window? ys i j = Center.window? xs i j := by
  have hlen := length_le_of_prefix_pub hp
  unfold Center.window?
  simp only [show ¬ (j > ys.length) by omega, show ¬ (j > xs.length) by omega, ↓reduceIte,
    extract_of_prefix_pub hp hj]

theorem coarsen_of_prefix_pub {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i j : Nat} (hj : j ≤ xs.length) (dir : CoarseDirPolicy) :
    BlockRule.coarsen ys i j dir = BlockRule.coarsen xs i j dir := by
  have hlen := length_le_of_prefix_pub hp
  unfold BlockRule.coarsen
  by_cases hij : i < j
  · simp only [hij, hj, show j ≤ ys.length by omega, and_self, ↓reduceIte,
      extract_of_prefix_pub hp hj]
  · simp [hij]

theorem nineAt_of_prefix_pub {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s : Nat} (hs : s + 9 ≤ xs.length) :
    nineAt ys s = nineAt xs s := by
  unfold nineAt
  dsimp only
  rw [window?_of_prefix_pub hp hs,
      coarsen_of_prefix_pub hp (by omega),
      coarsen_of_prefix_pub hp (by omega),
      coarsen_of_prefix_pub hp hs]

theorem find?_map_range_eq_some_iff_pub (m i s : Nat) (p : Nat → Bool) :
    ((List.range m).map (i + ·)).find? p = some s ↔
      i ≤ s ∧ s < i + m ∧ p s = true ∧ ∀ k, i ≤ k → k < s → p k = false := by
  induction m generalizing s with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.find?_nil, reduceCtorEq, Nat.add_zero, false_iff]
    omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.find?_append]
    cases hf : ((List.range m).map (i + ·)).find? p with
    | some r =>
      have ⟨hir, hrm, hpr, hminr⟩ := (ih r).mp hf
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hir, by omega, hpr, hminr⟩
      · rintro ⟨his, _, hps, hmins⟩
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := hmins r hir hlt; rw [hpr] at this; contradiction
        · have := hminr s his hgt; rw [hps] at this; contradiction
    | none =>
      have hnone : ∀ k, i ≤ k → k < i + m → p k = false := by
        intro k hk1 hk2
        exact Bool.eq_false_iff.mpr fun ht => by
          have hmem : k ∈ (List.range m).map (i + ·) :=
            List.mem_map.mpr ⟨k - i, List.mem_range.mpr (by omega), by omega⟩
          have := List.find?_eq_none.mp hf k hmem
          rw [ht] at this; contradiction
      simp only [Option.none_or, List.map_cons, List.map_nil, List.find?_cons, List.find?_nil]
      cases hpm : p (i + m) with
      | false =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨his, hsm, hps, _⟩
        by_cases hlt : s < i + m
        · have := hnone s his hlt; rw [hps] at this; contradiction
        · have heq : s = i + m := by omega
          rw [heq, hpm] at hps; contradiction
      | true =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨by omega, by omega, hpm, hnone⟩
        · rintro ⟨his, hsm, hps, _⟩
          by_contra hne
          have hlt : s < i + m := by omega
          have := hnone s his hlt; rw [hps] at this; contradiction

theorem firstSeedFrom_of_prefix_pub {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i s : Nat} (hs : firstSeedFrom xs i = some s) :
    firstSeedFrom ys i = some s := by
  have hlen := length_le_of_prefix_pub hp
  unfold firstSeedFrom at hs ⊢
  rw [find?_map_range_eq_some_iff_pub] at hs ⊢
  obtain ⟨his, hsm, hws, hmin⟩ := hs
  obtain ⟨_, hs3, _⟩ := (window?_some_iff_bounds xs s (s + 3)).mp hws
  refine ⟨his, by omega, ?_, ?_⟩
  · rwa [window?_of_prefix_pub hp hs3]
  · intro k hk1 hk2
    rw [window?_of_prefix_pub hp (by omega)]
    exact hmin k hk1 hk2

theorem takeWhile_append_of_lt_pub {α : Type _} (p : α → Bool) (l r : List α)
    (hlt : (l.takeWhile p).length < l.length) :
    (l ++ r).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp at hlt
  | cons a tail ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    cases hpa : p a with
    | false => simp
    | true =>
      simp only [List.takeWhile_cons, hpa, ↓reduceIte, List.length_cons] at hlt ⊢
      congr 1
      exact ih (by omega)

theorem takeWhile_length_ge_of_forall_pub {α : Type _} (p : α → Bool) (l : List α) (k : Nat)
    (hk : k ≤ l.length) (hall : ∀ m (hm : m < k), p (l[m]'(by omega)) = true) :
    k ≤ (l.takeWhile p).length := by
  induction l generalizing k with
  | nil => simp at hk; omega
  | cons a tail ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have h0 : p a = true := by simpa using hall 0 (by omega)
      simp only [List.takeWhile_cons, h0, ↓reduceIte, List.length_cons]
      have hsub := ih k' (by simp at hk; omega) (fun m hm => by
        have := hall (m + 1) (by omega)
        simpa using this)
      omega

theorem takeWhile_length_le_of_false_pub {α : Type _} (p : α → Bool) (l : List α) {m : Nat}
    (hm : m < l.length) (hf : p (l[m]'hm) = false) :
    (l.takeWhile p).length ≤ m := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a tail ih =>
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero] at hf
      simp [hf]
    | succ m' =>
      simp only [List.getElem_cons_succ] at hf
      simp only [List.takeWhile_cons]
      cases hpa : p a with
      | false => simp
      | true =>
        simp only [↓reduceIte, List.length_cons]
        have hsub := ih (m := m') (by simp at hm; omega) hf
        omega

theorem le_extRun_of_window?_pub {xs : List (Seg P)} {s n : Nat}
    (hw : (Center.window? xs s (s + n)).isSome = true) :
    n ≤ extRun xs s := by
  obtain ⟨h3, hlen, hseed, hext⟩ := (window?_some_iff_bounds xs s (s + n)).mp hw
  have hd : 3 ≤ (xs.drop s).length := by simp; omega
  unfold extRun
  cases hdrop : xs.drop s with
  | nil => simp [hdrop] at hd
  | cons a rest1 =>
    cases rest1 with
    | nil => simp [hdrop] at hd
    | cons b rest2 =>
      cases rest2 with
      | nil => simp [hdrop] at hd
      | cons c tail =>
        have ha : a = xs[s]'(by omega) := by
          have h0 := congrArg (fun l => l[0]?) hdrop
          simp [List.getElem?_drop, List.getElem?_eq_getElem (show s < xs.length by omega)] at h0
          exact h0.symm
        have hb : b = xs[s + 1]'(by omega) := by
          have h1 := congrArg (fun l => l[1]?) hdrop
          simp [List.getElem?_drop, List.getElem?_eq_getElem (show s + 1 < xs.length by omega)] at h1
          exact h1.symm
        have hc : c = xs[s + 2]'(by omega) := by
          have h2 := congrArg (fun l => l[2]?) hdrop
          simp [List.getElem?_drop, List.getElem?_eq_getElem (show s + 2 < xs.length by omega)] at h2
          exact h2.symm
        have hseed' : (seedBounds a b c).1 ≤ (seedBounds a b c).2 := by rwa [ha, hb, hc]
        simp only [hseed', ↓reduceDIte]
        have htail_len : tail.length = xs.length - s - 3 := by
          have hl := congrArg List.length hdrop
          simp at hl; omega
        have htw := takeWhile_length_ge_of_forall_pub
          (fun seg => decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed'⟩ seg.range))
          tail (n - 3) (by omega) (fun m hm => by
            have hget : tail[m]'(by omega) = xs[s + 3 + m]'(by omega) := by
              have hm' := congrArg (fun l => l[m + 3]?) hdrop
              simp only [List.getElem?_drop, List.getElem?_cons_succ] at hm'
              have hidx : s + (m + 3) = s + 3 + m := by omega
              rw [hidx, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hm'
              exact Option.some.inj hm'.symm
            rw [hget]
            exact decide_eq_true (by simpa only [ha, hb, hc] using hext (s + 3 + m) (by omega) (by omega)))
        omega

theorem extRun_le_of_not_overlaps_pub {xs : List (Seg P)} {s k : Nat} {z : Center P} {v : Seg P}
    (hw : Center.window? xs s (s + 3) = some z)
    (hk : s + 3 ≤ k) (hv : xs[k]? = some v) (hno : ¬ overlaps z.core v.range) :
    s + extRun xs s ≤ k := by
  have hklt : k < xs.length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (by omega : xs.length ≤ k)
    rw [hnone] at hv; contradiction
  obtain ⟨_, hlen3, _⟩ := win_fields hw
  have hxs3 : xs.extract s (s + 3) = [z.a, z.b, z.c] := by
    have he := (win_fields hw).1
    have hl : (xs.extract s (s + 3)).length = 3 := by rw [length_extract_eq]; omega
    rw [he] at hl
    cases hmore : z.more with
    | nil => simpa [Center.cover, hmore] using he
    | cons _ _ => simp [Center.cover, hmore] at hl
  have hd : 3 ≤ (xs.drop s).length := by simp; omega
  unfold extRun
  cases hdrop : xs.drop s with
  | nil => simp [hdrop] at hd
  | cons a rest1 =>
    cases rest1 with
    | nil => simp [hdrop] at hd
    | cons b rest2 =>
      cases rest2 with
      | nil => simp [hdrop] at hd
      | cons c tail =>
        have ha : a = z.a := by
          have h1 := congrArg (fun l => l[0]?) hdrop
          have h2 := congrArg (fun l => l[0]?) hxs3
          simp [List.getElem?_drop, List.extract] at h1 h2
          exact Option.some.inj (h1.symm.trans h2)
        have hb : b = z.b := by
          have h1 := congrArg (fun l => l[1]?) hdrop
          have h2 := congrArg (fun l => l[1]?) hxs3
          simp [List.getElem?_drop, List.extract] at h1 h2
          exact Option.some.inj (h1.symm.trans h2)
        have hc : c = z.c := by
          have h1 := congrArg (fun l => l[2]?) hdrop
          have h2 := congrArg (fun l => l[2]?) hxs3
          simp [List.getElem?_drop, List.extract] at h1 h2
          exact Option.some.inj (h1.symm.trans h2)
        subst ha; subst hb; subst hc
        simp only [z.seed, ↓reduceDIte]
        have htail_len : tail.length = xs.length - s - 3 := by
          have hl := congrArg List.length hdrop
          simp at hl; omega
        have hm_lt : k - (s + 3) < tail.length := by omega
        have hget : tail[k - (s + 3)]'hm_lt = v := by
          have hm' := congrArg (fun l => l[(k - (s + 3)) + 3]?) hdrop
          simp only [List.getElem?_drop, List.getElem?_cons_succ] at hm'
          have hidx : s + (k - (s + 3) + 3) = k := by omega
          rw [hidx, hv, List.getElem?_eq_getElem hm_lt] at hm'
          exact Option.some.inj hm'.symm
        have hf : decide (overlaps z.core (tail[k - (s + 3)]'hm_lt).range) = false := by
          rw [hget]; exact decide_eq_false hno
        have hle := takeWhile_length_le_of_false_pub
          (fun seg => decide (overlaps z.core seg.range)) tail hm_lt hf
        change s + (3 + (tail.takeWhile (fun seg => decide (overlaps z.core seg.range))).length) ≤ k
        omega

theorem extRun_of_prefix_pub {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s : Nat} (hws : (Center.window? xs s (s + 3)).isSome = true)
    (hlt : s + extRun xs s < xs.length) :
    extRun ys s = extRun xs s := by
  obtain ⟨rest, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  obtain ⟨_, hs3, _⟩ := (window?_some_iff_bounds xs s (s + 3)).mp hws
  have hd : 3 ≤ (xs.drop s).length := by simp; omega
  unfold extRun at hlt ⊢
  rw [List.drop_append_of_le_length (by omega)]
  cases hdrop : xs.drop s with
  | nil => simp [hdrop] at hd
  | cons a rest1 =>
    cases rest1 with
    | nil => simp [hdrop] at hd
    | cons b rest2 =>
      cases rest2 with
      | nil => simp [hdrop] at hd
      | cons c tail =>
        simp only [hdrop, List.cons_append] at hlt ⊢
        split at hlt
        · rename_i hseed
          simp only [hseed, ↓reduceDIte]
          have htail_len : tail.length = xs.length - s - 3 := by
            have hl := congrArg List.length hdrop; simp at hl; omega
          have hlt_tw : (tail.takeWhile (fun seg => decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range))).length < tail.length := by
            omega
          rw [takeWhile_append_of_lt_pub _ tail rest hlt_tw]
        · rename_i hnoseed
          simp only [hnoseed, ↓reduceDIte]

theorem earlyTimingPullback_breaks_core_lt_pub {xs : List (Seg P)} {s j : Nat}
    (hj : j ≤ xs.length) (he : earlyTimingPullback xs s j = true) :
    s + extRun xs s < j := by
  unfold earlyTimingPullback at he
  simp only [List.any_eq_true, List.mem_range] at he
  obtain ⟨extra, _, hex⟩ := he
  cases hw : Center.window? (xs.take j) s (s + 3 + extra) with
  | none => simp [hw] at hex
  | some z =>
    simp only [hw] at hex
    cases hdep : (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
    | none => simp [hdep] at hex
    | some k =>
      have hthird : z.thirdAt .up (xs.take j) k = true ∨ z.thirdAt .down (xs.take j) k = true := by
        cases h1 : z.departureIndex? .up (xs.take j) with
        | some k1 =>
          simp only [h1] at hdep
          have hk1 : k1 = k := Option.some.inj hdep
          subst hk1
          unfold Center.departureIndex? at h1
          exact Or.inl (List.find?_some h1)
        | none =>
          simp only [h1] at hdep
          unfold Center.departureIndex? at hdep
          exact Or.inr (List.find?_some hdep)
      have hstart : z.start = s := window_start_pub hw
      have hw3 : ∃ z3, Center.window? xs s (s + 3) = some z3 ∧ z3.core = z.core := by
        obtain ⟨_, _, hlj⟩ := win_fields hw
        have hw_xs : Center.window? xs s (s + 3 + extra) = some z := by
          have hpre_take : (xs.take j).isPrefixOf xs = true :=
            List.isPrefixOf_iff_prefix.mpr (List.take_prefix j xs)
          rwa [window?_of_prefix_pub hpre_take hlj]
        have hws3 : (Center.window? xs s (s + 3)).isSome = true :=
          window?_prefix (s + 3) (by rw [hw_xs]; rfl) (le_refl _) (by omega)
        obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp hws3
        refine ⟨z3, hz3, ?_⟩
        obtain ⟨e3, _, _⟩ := win_fields hz3
        obtain ⟨ez, _, _⟩ := win_fields hw_xs
        have hpref : xs.extract s (s + 3) <+: xs.extract s (s + 3 + extra) := by
          have h1 : xs.extract s (s + 3) = (xs.drop s).take 3 := by simp [List.extract]
          have h2 : xs.extract s (s + 3 + extra) = (xs.drop s).take (3 + extra) := by
            simp [List.extract, Nat.add_assoc]
          rw [h1, h2]
          exact List.take_prefix_take_left (l := xs.drop s) (show 3 ≤ 3 + extra by omega)
        rw [e3, ez] at hpref
        rcases hpref with ⟨t, ht⟩
        simp [Center.cover] at ht
        obtain ⟨ha, hb, hc, _⟩ := ht
        cases z3; cases z; simp_all [Center.core]
      obtain ⟨z3, hz3, hcore_eq⟩ := hw3
      have hbreak : ∃ back : Seg P, (xs.take j)[k + 1]? = some back ∧ ¬ overlaps z.core back.range ∧ s + 3 ≤ k := by
        rcases hthird with htu | htd
        · unfold Center.thirdAt Center.firstShapeIndex? at htu
          obtain ⟨hk3, hsh⟩ := Bool.and_eq_true_iff.mp htu
          have hk3' : s + 3 ≤ k := by have := of_decide_eq_true hk3; omega
          have hshape : z.thirdShapeAt .up (xs.take j) k = true := List.find?_some (beq_iff_eq.mp hsh)
          unfold Center.thirdShapeAt at hshape
          have h2 := (Bool.and_eq_true_iff.mp hshape).2
          cases hl : (xs.take j)[k]? with
          | none => simp [hl] at h2
          | some leave =>
            cases hb : (xs.take j)[k + 1]? with
            | none => simp [hl, hb] at h2
            | some back =>
              have h2' : (((k + 1 == z.stop) || ((k == z.stop) && decide (z.leavesUp leave))) &&
                  decide (z.thirdBuyEvent leave back)) = true := by
                simpa only [hl, hb] using h2
              have hbuy : z.thirdBuyEvent leave back := of_decide_eq_true (Bool.and_eq_true_iff.mp h2').2
              have hno : ¬ overlaps z.core back.range := by
                intro hov
                exact not_lt_of_ge (overlaps_iff.mp hov).2 hbuy.2.2
              exact ⟨back, rfl, hno, hk3'⟩
        · unfold Center.thirdAt Center.firstShapeIndex? at htd
          obtain ⟨hk3, hsh⟩ := Bool.and_eq_true_iff.mp htd
          have hk3' : s + 3 ≤ k := by have := of_decide_eq_true hk3; omega
          have hshape : z.thirdShapeAt .down (xs.take j) k = true := List.find?_some (beq_iff_eq.mp hsh)
          unfold Center.thirdShapeAt at hshape
          have h2 := (Bool.and_eq_true_iff.mp hshape).2
          cases hl : (xs.take j)[k]? with
          | none => simp [hl] at h2
          | some leave =>
            cases hb : (xs.take j)[k + 1]? with
            | none => simp [hl, hb] at h2
            | some back =>
              have h2' : (((k + 1 == z.stop) || ((k == z.stop) && decide (z.leavesDown leave))) &&
                  decide (z.thirdSellEvent leave back)) = true := by
                simpa only [hl, hb] using h2
              have hsell : z.thirdSellEvent leave back := of_decide_eq_true (Bool.and_eq_true_iff.mp h2').2
              have hno : ¬ overlaps z.core back.range := by
                intro hov
                exact not_lt_of_ge (overlaps_iff.mp hov).1 hsell.2.2
              exact ⟨back, rfl, hno, hk3'⟩
      obtain ⟨back, hbk, hno, hk3'⟩ := hbreak
      have hk1_lt : k + 1 < (xs.take j).length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hbk; contradiction
      have hk1_j : k + 1 < j := by simp [List.length_take] at hk1_lt; omega
      have hxs_k1 : xs[k + 1]? = some back := by
        rwa [List.getElem?_take_of_lt hk1_j] at hbk
      have hle := extRun_le_of_not_overlaps_pub hz3 (by omega) hxs_k1 (hcore_eq ▸ hno)
      have _ := hj
      omega

theorem earlyTimingPullback_of_prefix_pub {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s j : Nat} (hj : j ≤ xs.length) :
    earlyTimingPullback ys s j = earlyTimingPullback xs s j := by
  obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  unfold earlyTimingPullback
  simp [List.take_append_of_le_length hj]

theorem window9_imp_no_earlyPullback_pub {xs : List (Seg P)} {s j : Nat}
    (hw9 : (Center.window? xs s (s + 9)).isSome = true) (hj : j ≤ s + 9) :
    earlyTimingPullback xs s j = false := by
  obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs s (s + 9)).mp hw9
  have hge9 : 9 ≤ extRun xs s := le_extRun_of_window?_pub hw9
  by_contra hne
  have ht : earlyTimingPullback xs s j = true := by
    cases h : earlyTimingPullback xs s j <;> simp_all
  have hlt := earlyTimingPullback_breaks_core_lt_pub (by omega) ht
  omega

theorem window9_none_of_prefix_of_extRun_lt {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s : Nat} (hws : (Center.window? xs s (s + 3)).isSome = true)
    (hlt : s + extRun xs s < xs.length) (hnone : (Center.window? xs s (s + 9)).isSome = false) :
    (Center.window? ys s (s + 9)).isSome = false := by
  have hlt9 : extRun xs s < 9 := by
    by_contra hge
    push Not at hge
    have h9 : s + 9 ≤ xs.length := by omega
    -- If extRun xs s ≥ 9 and s + 9 ≤ xs.length, then window? xs s (s + 9) is some!
    obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp hws
    have hdrop_len : 3 ≤ (xs.drop s).length := by simp; omega
    unfold extRun at hge
    cases hdrop : xs.drop s with
    | nil => simp [hdrop] at hdrop_len
    | cons a r1 =>
      cases r1 with
      | nil => simp [hdrop] at hdrop_len
      | cons b r2 =>
        cases r2 with
        | nil => simp [hdrop] at hdrop_len
        | cons c tail =>
          simp only [hdrop] at hge
          split at hge
          · rename_i hseed
            have htw6 : 6 ≤ (tail.takeWhile (fun seg =>
                decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range))).length := by omega
            have hwin9 : (Center.window? xs s (s + 9)).isSome = true := by
              rw [window?_some_iff_bounds]
              have ha : xs[s]'(by omega) = a := by
                have h0 := congrArg (fun l => l[0]?) hdrop
                simp [List.getElem?_drop, List.getElem?_eq_getElem (show s < xs.length by omega)] at h0
                exact h0
              have hb : xs[s + 1]'(by omega) = b := by
                have h1 := congrArg (fun l => l[1]?) hdrop
                simp [List.getElem?_drop, List.getElem?_eq_getElem (show s + 1 < xs.length by omega)] at h1
                exact h1
              have hc : xs[s + 2]'(by omega) = c := by
                have h2 := congrArg (fun l => l[2]?) hdrop
                simp [List.getElem?_drop, List.getElem?_eq_getElem (show s + 2 < xs.length by omega)] at h2
                exact h2
              refine ⟨by omega, h9, by simpa [ha, hb, hc] using hseed, ?_⟩
              intro m hm1 hm2
              have hm_sub : m - (s + 3) < (tail.takeWhile (fun seg =>
                  decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range))).length := by omega
              have hmem : (tail.takeWhile (fun seg =>
                  decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range)))[m - (s + 3)]'hm_sub ∈
                  tail.takeWhile (fun seg =>
                    decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range)) :=
                List.getElem_mem hm_sub
              have hmem_tw : ∀ (p : Seg P → Bool) (l : List (Seg P)) {x : Seg P},
                  x ∈ l.takeWhile p → p x = true := by
                intro p l x hx
                induction l with
                | nil => simp at hx
                | cons y tl ih =>
                  simp only [List.takeWhile_cons] at hx
                  cases hpy : p y with
                  | false => simp [hpy] at hx
                  | true =>
                    simp only [hpy, ↓reduceIte, List.mem_cons] at hx
                    rcases hx with rfl | htl
                    · exact hpy
                    · exact ih htl
              have hpred := of_decide_eq_true (hmem_tw _ tail hmem)
              have hpref_tw : tail.takeWhile (fun seg =>
                  decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range)) <+: tail :=
                List.takeWhile_prefix _
              have heq_el : (tail.takeWhile (fun seg =>
                  decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range)))[m - (s + 3)]'hm_sub =
                  xs[m]'(by omega) := by
                have h1 : (tail.takeWhile _)[m - (s + 3)]? = tail[m - (s + 3)]? :=
                  (getElem?_of_prefix_pub (List.isPrefixOf_iff_prefix.mpr hpref_tw) hm_sub).symm
                have htail_len : tail.length = xs.length - s - 3 := by
                  have hl := congrArg List.length hdrop; simp at hl; omega
                have h2 : tail[m - (s + 3)]? = xs[m]? := by
                  have hm' := congrArg (fun l => l[(m - (s + 3)) + 3]?) hdrop
                  simp only [List.getElem?_drop, List.getElem?_cons_succ] at hm'
                  have hidx : s + (m - (s + 3) + 3) = m := by omega
                  rw [hidx] at hm'; exact hm'.symm
                rw [h2, List.getElem?_eq_getElem hm_sub, List.getElem?_eq_getElem (by omega)] at h1
                exact Option.some.inj h1
              rw [heq_el] at hpred
              simpa only [ha, hb, hc] using hpred
            rw [hwin9] at hnone; contradiction
          · omega
  have hext_eq : extRun ys s = extRun xs s := extRun_of_prefix_pub hp hws hlt
  by_contra hne
  have hys9 : (Center.window? ys s (s + 9)).isSome = true := by
    cases h : (Center.window? ys s (s + 9)).isSome <;> simp_all
  have hge9 := le_extRun_of_window?_pub hys9
  omega

end PrefixPublic

section CarryNineInterfaceLaws

universe u
variable {P : Type u} [LinearOrder P]

private theorem carryClass_default_unfold (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    carryClass CarryNineParams.default xs past i j =
      match firstSeedFrom xs i with
      | none => none
      | some seed =>
        if j > xs.length || j < seed + 3 then none else
          let cap := seed + 9
          if cap ≤ j && (Center.window? xs seed cap).isSome then
            if j != cap then none
            else if nineAt xs seed then some 1 else some 0
          else if earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j) then some 1
          else if cap ≤ j then none
          else
            match Center.window? xs seed j, xs[j]? with
            | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
            | _, _ => none := by
  have he : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
  have ht : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
  unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd?
  simp only [Option.bind_eq_bind, he, ht, Bool.false_eq_true, ↓reduceIte]
  cases firstSeedFrom xs i with
  | none => rfl
  | some seed =>
    simp only [Option.bind_some]
    by_cases hg : (decide (j > xs.length) || decide (j < seed + 3)) = true
    · simp only [hg, ↓reduceIte]
    · have hgf : (decide (j > xs.length) || decide (j < seed + 3)) = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      by_cases hcap : (decide (seed + 9 ≤ j) && (Center.window? xs seed (seed + 9)).isSome) = true
      · simp only [hcap, ↓reduceIte]
        by_cases hne : (j != seed + 9) = true
        · simp only [hne, ↓reduceIte]
        · have hnef : (j != seed + 9) = false := Bool.eq_false_iff.mpr hne
          have hjeq : j = seed + 9 := by simpa using hnef
          simp only [hjeq]
          cases nineAt xs seed <;> simp
      · have hcapf : (decide (seed + 9 ≤ j) && (Center.window? xs seed (seed + 9)).isSome) = false :=
          Bool.eq_false_iff.mpr hcap
        simp only [hcapf, Bool.false_eq_true, ↓reduceIte]
        rfl

/-- 现行默认档五项接口律之 `contracts`。 -/
theorem carryNine_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!((carryNineRule CarryNineParams.default).rank k xs past i j).isSome ||
      decide (i < j ∧ j ≤ xs.length)) = true := by
  cases hr : (carryNineRule CarryNineParams.default).rank k xs past i j with
  | none => simp
  | some sc =>
    simp only [Option.isSome_some, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    have hc : (carryClass CarryNineParams.default xs past i j).isSome = true := by
      unfold carryNineRule carryScore at hr
      cases h : carryClass CarryNineParams.default xs past i j <;> simp_all
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
    exact PreTower.class_bounds hv

/-- 现行默认档五项接口律之 `seeded`。 -/
theorem carryNine_seeded (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!((carryNineRule CarryNineParams.default).rank k xs past i j).isSome ||
      (decide (i + 3 ≤ j) && (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n)))) = true := by
  cases hr : (carryNineRule CarryNineParams.default).rank k xs past i j with
  | none => simp
  | some sc =>
    simp only [Option.isSome_some, Bool.not_true, Bool.false_or, Bool.and_eq_true_iff,
      decide_eq_true_eq, List.any_eq_true, List.mem_range]
    have hc : (carryClass CarryNineParams.default xs past i j).isSome = true := by
      unfold carryNineRule carryScore at hr
      cases h : carryClass CarryNineParams.default xs past i j <;> simp_all
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
    rw [carryClass_default_unfold] at hv
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hv
    | some seed =>
      simp only [hs] at hv
      have his : i ≤ seed := firstSeed_ge_pub hs
      have hseed : Center.CanSeedCenter xs seed = true := firstSeedFrom_canSeed_pub hs
      have hguard : ¬ (j > xs.length ∨ j < seed + 3) := by
        intro hbad
        have ht : (decide (j > xs.length) || decide (j < seed + 3)) = true := by
          rcases hbad with h1 | h2
          · simp [h1]
          · simp [h2]
        simp [ht] at hv
      have hs3 : seed + 3 ≤ j := by omega
      refine ⟨by omega, seed - i, by omega, ?_⟩
      rwa [show i + (seed - i) = seed by omega]

theorem carryClass_default_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryClass CarryNineParams.default (xs.map (Seg.mapEmb f)) past i j =
      carryClass CarryNineParams.default xs past i j := by
  rw [carryClass_default_unfold, carryClass_default_unfold]
  rw [firstSeedFrom_mapEmb, List.length_map]
  cases firstSeedFrom xs i with
  | none => rfl
  | some seed =>
    dsimp only
    split
    · rfl
    · rw [window?_isSome_mapEmb, nineAt_mapEmb, earlyTimingPullback_mapEmb,
          list_extract_map, blockExtWithin_mapEmb]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rw [window?_mapEmb, List.getElem?_map]
            cases Center.window? xs seed j with
            | none => rfl
            | some z =>
              cases xs[j]? with
              | none => rfl
              | some leave =>
                simp only [Option.map_some, Center.extendsWith]
                have hcore : (mapCenterEmb f z).core = mapBarEmb f z.core := by
                  simp only [Center.core, mapCenterEmb, seedBounds_mapEmb, mapBarEmb]
                simp only [hcore, Seg.mapEmb, overlaps_mapEmb_iff]

/-- 现行默认档五项接口律之 `orderInvariant`。 -/
theorem carryNine_orderInvariant {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    (carryNineRule CarryNineParams.default).rank k (xs.map (Seg.mapEmb f)) past i j =
      (carryNineRule CarryNineParams.default).rank k xs past i j ∧
    (carryNineRule CarryNineParams.default).confirmed k (xs.map (Seg.mapEmb f)) past i j =
      (carryNineRule CarryNineParams.default).confirmed k xs past i j := by
  have hsc : carryScore CarryNineParams.default (xs.map (Seg.mapEmb f)) past i j =
      carryScore CarryNineParams.default xs past i j := by
    unfold carryScore
    simp only [carryClass_default_mapEmb]
  refine ⟨hsc, ?_⟩
  unfold carryNineRule
  simp only [hsc, atCarryCap_mapEmb, carryClass_default_mapEmb]

theorem carryClass_default_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryClass CarryNineParams.default (xs.map dualSeg) past i j =
      carryClass CarryNineParams.default xs past i j := by
  rw [carryClass_default_unfold, carryClass_default_unfold]
  rw [firstSeedFrom_dual, List.length_map]
  cases firstSeedFrom xs i with
  | none => rfl
  | some seed =>
    dsimp only
    split
    · rfl
    · rw [window?_isSome_dual, nineAt_dual, earlyTimingPullback_dual,
          list_extract_map, blockExtWithin_dual]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rw [window?_dual, List.getElem?_map]
            cases Center.window? xs seed j with
            | none => rfl
            | some z =>
              cases xs[j]? with
              | none => rfl
              | some leave =>
                simp only [Option.map_some, Center.extendsWith]
                have hcore : z.dual.core = dualBar z.core := by
                  simp only [Center.core, Center.dual, seedBounds_dual, dualBar]
                simp only [hcore, dualSeg, overlaps_dual_iff]

/-- 现行默认档五项接口律之 `mirrorInvariant`。 -/
theorem carryNine_mirrorInvariant {A : Type u} [LinearOrder A]
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    (carryNineRule CarryNineParams.default).rank k (xs.map dualSeg) past i j =
      (carryNineRule CarryNineParams.default).rank k xs past i j ∧
    (carryNineRule CarryNineParams.default).confirmed k (xs.map dualSeg) past i j =
      (carryNineRule CarryNineParams.default).confirmed k xs past i j := by
  have hsc : carryScore CarryNineParams.default (xs.map dualSeg) past i j =
      carryScore CarryNineParams.default xs past i j := by
    unfold carryScore
    simp only [carryClass_default_dual]
  refine ⟨hsc, ?_⟩
  unfold carryNineRule
  simp only [hsc, atCarryCap_dual, carryClass_default_dual]

private theorem carryScore_le_two (xs : List (Seg P)) (past : List Nat) (i j sc : Nat)
    (h : carryScore CarryNineParams.default xs past i j = some sc) : sc ≤ 2 := by
  unfold carryScore at h
  cases hc : carryClass CarryNineParams.default xs past i j with
  | none => simp [hc] at h
  | some c =>
    cases c with
    | zero => simp [hc] at h; omega
    | succ c' =>
      cases c' with
      | zero =>
        simp only [hc] at h
        split at h <;> (simp at h; omega)
      | succ _ => simp [hc] at h

private theorem carryNine_preferred_of_score_two (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i j : Nat)
    (h : carryScore CarryNineParams.default xs past i j = some 2) :
    (carryNineRule CarryNineParams.default).preferred k xs past i j = true := by
  have hc : carryClass CarryNineParams.default xs past i j = some 1 := by
    unfold carryScore at h
    cases hc' : carryClass CarryNineParams.default xs past i j with
    | none => simp [hc'] at h
    | some v =>
      cases v with
      | zero => simp [hc'] at h
      | succ v' =>
        cases v' with
        | zero => rfl
        | succ _ => simp [hc'] at h
  have ⟨hij, hjlen⟩ := PreTower.class_bounds hc
  unfold BlockRule.preferred
  simp only [carryNineRule, h, hij, hjlen, and_self, decide_true, Bool.true_and]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨_, _, hrank⟩ := mem_ends (carryNineRule CarryNineParams.default) k xs he
  exact decide_eq_true (carryScore_le_two xs past i e.1 e.2 hrank)

/-- 现行默认档五项接口律之 `stable`（覆盖 `score = some 2` 与普通九段封顶确认双通道）。 -/
theorem carryNine_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!((carryNineRule CarryNineParams.default).confirmed k xs past i j) || !(xs.isPrefixOf ys) ||
      (((carryNineRule CarryNineParams.default).rank k xs past i j).isSome &&
        (carryNineRule CarryNineParams.default).preferred k xs past i j &&
        decide ((carryNineRule CarryNineParams.default).rank k ys past i j =
          (carryNineRule CarryNineParams.default).rank k xs past i j) &&
        (carryNineRule CarryNineParams.default).preferred k ys past i j &&
        (carryNineRule CarryNineParams.default).confirmed k ys past i j)) = true := by
  by_cases hconf : (carryNineRule CarryNineParams.default).confirmed k xs past i j = true
  · by_cases hpref : xs.isPrefixOf ys = true
    · simp only [hconf, hpref, Bool.not_true, Bool.false_or]
      have hlen_le := length_le_of_prefix_pub hpref
      -- 分两种确认通道
      unfold carryNineRule at hconf
      dsimp only at hconf
      rcases Bool.or_eq_true_iff.mp hconf with hsc2 | hcap_conf
      · -- 通道 1：score == some 2
        have hsc2' : carryScore CarryNineParams.default xs past i j = some 2 := beq_iff_eq.mp hsc2
        have hinfo := PreTower.score_info hsc2'
        have ⟨hc1, hno_early⟩ :
            carryClass CarryNineParams.default xs past i j = some 1 ∧
            ∀ t < j, carryClass CarryNineParams.default xs past i t ≠ some 1 := by
          rcases hinfo with ⟨_, h0⟩ | ⟨hc1, h1 | ⟨_, hne⟩⟩
          · omega
          · omega
          · exact ⟨hc1, hne⟩
        have ⟨hij, hjlen⟩ := PreTower.class_bounds hc1
        -- 证明延拓后 carryScore ys past i j = some 2
        have hys_sc2 : carryScore CarryNineParams.default ys past i j = some 2 := by
          have hc1_copy := hc1
          rw [carryClass_default_unfold] at hc1_copy
          cases hs : firstSeedFrom xs i with
          | none => simp [hs] at hc1_copy
          | some seed =>
            simp only [hs] at hc1_copy
            have hs_ys : firstSeedFrom ys i = some seed := firstSeedFrom_of_prefix_pub hpref hs
            have hws3 : (Center.window? xs seed (seed + 3)).isSome = true := firstSeedFrom_window_pub hs
            have his : i ≤ seed := firstSeed_ge_pub hs
            have hjge3 : seed + 3 ≤ j := by
              by_contra hlt
              have htrue : (decide (j > xs.length) || decide (j < seed + 3)) = true := by
                simp [show j < seed + 3 by omega]
              simp [htrue] at hc1_copy
            have hng : (decide (j > xs.length) || decide (j < seed + 3)) = false := by
              rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
            simp only [hng, Bool.false_eq_true, ↓reduceIte] at hc1_copy
            by_cases hw9 : (Center.window? xs seed (seed + 9)).isSome = true
            · -- 子情形 1a：九段升级（nineAt xs seed = true ∧ j = seed + 9）
              obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs seed (seed + 9)).mp hw9
              have hcy := carryClass_of_window9 (past := past) (j := j) hs hw9
              rw [hc1] at hcy
              have hjeq : j = seed + 9 := by
                by_contra hne
                simp [hne] at hcy
              have hna : nineAt xs seed = true := by
                subst hjeq
                cases h : nineAt xs seed <;> simp [h] at hcy; rfl
              have hw9_ys : (Center.window? ys seed (seed + 9)).isSome = true := by
                rwa [window?_of_prefix_pub hpref hlen9]
              have hna_ys : nineAt ys seed = true := by
                rwa [nineAt_of_prefix_pub hpref hlen9]
              have hcy_ys : ∀ t, carryClass CarryNineParams.default ys past i t =
                  if t == seed + 9 then some 1 else none := fun t => by
                rw [carryClass_of_window9 (past := past) hs_ys hw9_ys, hna_ys]
                rfl
              unfold carryScore
              rw [hcy_ys j, show (j == seed + 9) = true by simp [hjeq]]
              simp only [↓reduceIte]
              have hno : ((List.range j).any fun t => carryClass CarryNineParams.default ys past i t == some 1) = false := by
                apply Bool.eq_false_iff.mpr
                intro h
                obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
                have htlt : t < j := List.mem_range.mp ht
                rw [hcy_ys t] at hct
                have : (t == seed + 9) = false := by simp [show t ≠ seed + 9 by omega]
                simp [this] at hct
              rw [hno]; rfl
            · -- 子情形 1b：途径二（earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)）
              have hw9f : (Center.window? xs seed (seed + 9)).isSome = false := Bool.eq_false_iff.mpr hw9
              simp only [hw9f, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hc1_copy
              have hep_blk : (earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)) = true := by
                by_contra hne
                have hf : (earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)) = false :=
                  Bool.eq_false_iff.mpr hne
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hc1_copy
                split at hc1_copy
                · contradiction
                · cases hwj : Center.window? xs seed j <;> cases hxj : xs[j]? <;>
                    simp [hwj, hxj] at hc1_copy
              obtain ⟨hep, hblk⟩ := Bool.and_eq_true_iff.mp hep_blk
              have hext_lt : seed + extRun xs seed < j := earlyTimingPullback_breaks_core_lt_pub hjlen hep
              have hw9_ys : (Center.window? ys seed (seed + 9)).isSome = false :=
                window9_none_of_prefix_of_extRun_lt hpref hws3 (by omega) hw9f
              have hclass_le : ∀ t ≤ j, carryClass CarryNineParams.default ys past i t =
                  carryClass CarryNineParams.default xs past i t := by
                intro t htle
                rw [carryClass_default_unfold, carryClass_default_unfold, hs_ys, hs]
                dsimp only
                have htlen : t ≤ xs.length := by omega
                have hgt_xs : ¬ (t > xs.length) := by omega
                have hgt_ys : ¬ (t > ys.length) := by omega
                simp only [hgt_xs, hgt_ys, decide_false, Bool.false_or]
                split
                · rfl
                · simp only [hw9f, hw9_ys, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                    earlyTimingPullback_of_prefix_pub hpref htlen, extract_of_prefix_pub hpref htlen]
                  split
                  · rfl
                  · split
                    · rfl
                    · rw [window?_of_prefix_pub hpref htlen]
                      by_cases htlt : t < xs.length
                      · rw [getElem?_of_prefix_pub hpref htlt]
                      · -- t = xs.length; 此时 xs[t]? = none, 若 ys[t]? = some v 也只可能返回 some 0 ≠ some 1
                        -- wait: 等式需要精确相等吗？仅需对 t = j 相等且 t < j 不为 some 1!
                        -- 但此处 t ≤ j ≤ xs.length，若 t = xs.length 则 t = j，此时已走进 hep_blk 分支，
                        -- 不会落到这里！
                        have htj : t = j := by omega
                        subst htj
                        simp [hep_blk] at *
              have hys_c1 : carryClass CarryNineParams.default ys past i j = some 1 := by
                rw [hclass_le j (le_refl _)]; exact hc1
              unfold carryScore
              rw [hys_c1]
              have hno : ((List.range j).any fun t => carryClass CarryNineParams.default ys past i t == some 1) = false := by
                apply Bool.eq_false_iff.mpr
                intro h
                obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
                have htlt : t < j := List.mem_range.mp ht
                rw [hclass_le t (by omega)] at hct
                exact hno_early t htlt (beq_iff_eq.mp hct)
              rw [hno]; rfl
        have hpref_xs := carryNine_preferred_of_score_two k xs past i j hsc2'
        have hpref_ys := carryNine_preferred_of_score_two k ys past i j hys_sc2
        have hconf_ys : (carryNineRule CarryNineParams.default).confirmed k ys past i j = true := by
          unfold carryNineRule
          simp [hys_sc2]
        simp only [carryNineRule] at hpref_xs hpref_ys ⊢
        simp [hsc2', hys_sc2, hpref_xs, hpref_ys]
      · -- 通道 2：atCarryCap ∧ 无更早 some 1
        obtain ⟨hcap_a, _⟩ := Bool.and_eq_true_iff.mp hcap_conf
        obtain ⟨_, hcap⟩ := Bool.and_eq_true_iff.mp hcap_a
        have hcap' : (firstSeedFrom xs i).any (fun seed => j == seed + 9 && (Center.window? xs seed j).isSome) = true := hcap
        cases hs : firstSeedFrom xs i with
        | none => simp [hs] at hcap'
        | some seed =>
          simp only [hs, Option.any_some, Bool.and_eq_true_iff, beq_iff_eq] at hcap'
          obtain ⟨hjeq, hw9⟩ := hcap'
          subst hjeq
          obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds xs seed (seed + 9)).mp hw9
          have hs_ys : firstSeedFrom ys i = some seed := firstSeedFrom_of_prefix_pub hpref hs
          have hw9_ys : (Center.window? ys seed (seed + 9)).isSome = true := by
            rwa [window?_of_prefix_pub hpref hlen9]
          have hna_eq : nineAt ys seed = nineAt xs seed := nineAt_of_prefix_pub hpref hlen9
          have hcx : ∀ t, carryClass CarryNineParams.default xs past i t =
              if t == seed + 9 then some (if nineAt xs seed then 1 else 0) else none := fun t =>
            carryClass_of_window9 hs hw9
          have hcy : ∀ t, carryClass CarryNineParams.default ys past i t =
              if t == seed + 9 then some (if nineAt xs seed then 1 else 0) else none := fun t => by
            rw [carryClass_of_window9 hs_ys hw9_ys, hna_eq]
          have hsc_eq : carryScore CarryNineParams.default ys past i (seed + 9) =
              carryScore CarryNineParams.default xs past i (seed + 9) := by
            unfold carryScore
            simp only [hcx, hcy]
          have hrank_isSome : (carryScore CarryNineParams.default xs past i (seed + 9)).isSome = true := by
            unfold carryScore
            rw [hcx (seed + 9)]
            cases nineAt xs seed <;> simp
          have his : i ≤ seed := firstSeed_ge_pub hs
          have hpref_xs : (carryNineRule CarryNineParams.default).preferred k xs past i (seed + 9) = true := by
            unfold BlockRule.preferred
            cases hsc : (carryNineRule CarryNineParams.default).rank k xs past i (seed + 9) with
            | none => change carryScore CarryNineParams.default xs past i (seed + 9) = none at hsc; simp [hsc] at hrank_isSome
            | some sc =>
              simp only [show i < seed + 9 by omega, hlen9, and_self, decide_true, Bool.true_and]
              apply List.all_eq_true.mpr
              intro ⟨e1, e2⟩ he
              obtain ⟨_, _, hr⟩ := mem_ends (carryNineRule CarryNineParams.default) k xs he
              have heq : e1 = seed + 9 := by
                by_contra hne
                change carryScore CarryNineParams.default xs past i e1 = some e2 at hr
                unfold carryScore at hr
                rw [hcx e1] at hr
                simp [hne] at hr
              subst heq
              rw [hsc] at hr
              exact decide_eq_true (le_of_eq (Option.some.inj hr).symm)
          have hpref_ys : (carryNineRule CarryNineParams.default).preferred k ys past i (seed + 9) = true := by
            unfold BlockRule.preferred
            cases hsc : (carryNineRule CarryNineParams.default).rank k ys past i (seed + 9) with
            | none =>
              change carryScore CarryNineParams.default ys past i (seed + 9) = none at hsc
              rw [hsc_eq] at hsc; simp [hsc] at hrank_isSome
            | some sc =>
              simp only [show i < seed + 9 by omega, show seed + 9 ≤ ys.length by omega,
                and_self, decide_true, Bool.true_and]
              apply List.all_eq_true.mpr
              intro ⟨e1, e2⟩ he
              obtain ⟨_, _, hr⟩ := mem_ends (carryNineRule CarryNineParams.default) k ys he
              have heq : e1 = seed + 9 := by
                by_contra hne
                change carryScore CarryNineParams.default ys past i e1 = some e2 at hr
                unfold carryScore at hr
                rw [hcy e1] at hr
                simp [hne] at hr
              subst heq
              rw [hsc] at hr
              exact decide_eq_true (le_of_eq (Option.some.inj hr).symm)
          have hconf_ys : (carryNineRule CarryNineParams.default).confirmed k ys past i (seed + 9) = true := by
            unfold carryNineRule
            apply Bool.or_eq_true_iff.mpr
            right
            apply Bool.and_eq_true_iff.mpr
            constructor
            · apply Bool.and_eq_true_iff.mpr
              refine ⟨rfl, ?_⟩
              unfold atCarryCap carrySeed? carryStart CarryNineParams.default
              simp [hs_ys, hw9_ys]
            · simp only [Bool.not_eq_true']
              apply Bool.eq_false_iff.mpr
              intro h
              obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp h
              have htlt : t < seed + 9 := List.mem_range.mp ht
              rw [hcy t] at hct
              have : (t == seed + 9) = false := by simp [show t ≠ seed + 9 by omega]
              simp [this] at hct
          have hrank_eq : (carryNineRule CarryNineParams.default).rank k ys past i (seed + 9) =
              (carryNineRule CarryNineParams.default).rank k xs past i (seed + 9) := hsc_eq
          have hrank_is : ((carryNineRule CarryNineParams.default).rank k xs past i (seed + 9)).isSome = true :=
            hrank_isSome
          simp only [hrank_is, hpref_xs, hrank_eq, hpref_ys, hconf_ys, decide_true, Bool.and_self]
    · simp [hpref]
  · simp [hconf]

/-- 现行默认档 `carryNineRule CarryNineParams.default` 满足全部五项 `InterfaceLaws`。 -/
theorem carryNine_interfaceLaws : InterfaceLaws (carryNineRule.{u} CarryNineParams.default) := by
  intro A B _ _ k xs ys f past i j
  unfold checkStageInterfaceLaws
  have h1 := carryNine_contracts k xs past i j
  have h2 := carryNine_seeded k xs past i j
  have ⟨h3a, h3b⟩ := carryNine_orderInvariant k xs f past i j
  have ⟨h4a, h4b⟩ := carryNine_mirrorInvariant k xs past i j
  have h5 := carryNine_stable k xs ys past i j
  simp only [h1, h2, h3a, h3b, h4a, h4b, h5, decide_true, Bool.and_self]

end CarryNineInterfaceLaws

end ChanExplore.CommonLaws
