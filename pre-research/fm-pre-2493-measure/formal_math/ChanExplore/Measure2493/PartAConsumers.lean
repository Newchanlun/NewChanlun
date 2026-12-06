import ChanExplore.Measure2493.BaseDefs
import Chan.Defs.Level.TrendType
import Chan.Defs.Signal.Phase
import Chan.Defs.Signal.Points
import Chan.Defs.Dynamics.Potential
import Chan.Defs.Dynamics.ForceSpec
import Chan.Defs.Dynamics.StructImpulse
import Chan.Defs.Dynamics.Divergence

namespace ChanExplore.Measure2493.PartA

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.CanonicalTower
open ChanExplore.Measure2493

/-!
# A 项：逆向块方向标签对主干消费者的影响

本模块分三部分：
1. 不读取上层段方向 `Seg.dir` 的消费者：在任意保持 `Seg.range`（及必要时 `Seg.source`）的段列重标下，
   结果逐点不变（一般全称定理）。
2. 结构性矛盾定理：任何逆向块在现行 `.firstSegment` 方向标签下，不存在绑定底层真实首尾价的
   `DirectedEndpoints`（因此无法构造绑定真实端点的 `StageLedger`、`Decomposition`、`DivFrame`、`ImpulseLeg`）；
   按真实净方向 `relabelSegNet` 改标后则恒存在。
3. 读取 `Seg.dir` 的全部主干消费者：在真实规范塔（`ValidDecomp = true ∧ IsLocalCanonical = true`）第 1 层上，
   逐一给出内核见证，证明现行方向标签与真实净方向 `relabelStageNet` 给出不同结论。
-/

section DirectionInvariantConsumers

universe u
variable {P : Type u} [LinearOrder P]

/-- 两个段列逐项具有相同的价格区间 `range`（允许 `.dir` 与 `.source` 不同）。 -/
def SameRanges (xs ys : List (Seg P)) : Prop :=
  xs.map Seg.range = ys.map Seg.range

theorem sameRanges_length {xs ys : List (Seg P)} (h : SameRanges xs ys) :
    xs.length = ys.length := by
  have := congrArg List.length h
  simpa using this

theorem sameRanges_getElem? {xs ys : List (Seg P)} (h : SameRanges xs ys) (i : Nat) :
    (xs[i]?).map Seg.range = (ys[i]?).map Seg.range := by
  have h1 : (xs.map Seg.range)[i]? = (ys.map Seg.range)[i]? := by rw [h]
  simpa [List.getElem?_map] using h1

theorem sameRanges_drop {xs ys : List (Seg P)} (h : SameRanges xs ys) (k : Nat) :
    SameRanges (xs.drop k) (ys.drop k) := by
  unfold SameRanges at h ⊢
  rw [List.map_drop, List.map_drop, h]

theorem sameRanges_extract {xs ys : List (Seg P)} (h : SameRanges xs ys) (i j : Nat) :
    SameRanges (xs.extract i j) (ys.extract i j) := by
  unfold SameRanges at h ⊢
  rw [List.extract_eq_take_drop, List.extract_eq_take_drop,
      List.map_take, List.map_drop, List.map_take, List.map_drop, h]

theorem sameRanges_of_relabelStageNet (base : List (Seg P)) (cuts : List Nat) (ys : List (Seg P))
    (hlen : (cuts.zip cuts.tail).length = ys.length) :
    SameRanges (relabelStageNet base cuts ys) ys := by
  have h := relabelStageNet_preserves_range_source base cuts ys hlen
  unfold SameRanges
  have h1 := congrArg (List.map Prod.fst) h
  simpa [List.map_map, Function.comp_def] using h1

/-- 1. `Center.seedBounds` 只读 `range`，与段方向无关。 -/
theorem seedBounds_eq_of_sameRange {a b c a' b' c' : Seg P}
    (ha : a.range = a'.range) (hb : b.range = b'.range) (hc : c.range = c'.range) :
    Center.seedBounds a b c = Center.seedBounds a' b' c' := by
  simp [Center.seedBounds, ha, hb, hc]

/-- 2. `Center.CanSeedCenter` 只读 `range`，在重标方向下恒不变。 -/
theorem canSeedCenter_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i : Nat) :
    Center.CanSeedCenter xs i = Center.CanSeedCenter ys i := by
  unfold Center.CanSeedCenter
  have h0 := sameRanges_getElem? h i
  have h1 := sameRanges_getElem? h (i + 1)
  have h2 := sameRanges_getElem? h (i + 2)
  cases hx0 : xs[i]? <;> cases hy0 : ys[i]?
  · rfl
  · rw [hx0, hy0] at h0; simp at h0
  · rw [hx0, hy0] at h0; simp at h0
  · rw [hx0, hy0] at h0; simp only [Option.map_some, Option.some.injEq] at h0
    cases hx1 : xs[i + 1]? <;> cases hy1 : ys[i + 1]?
    · rfl
    · rw [hx1, hy1] at h1; simp at h1
    · rw [hx1, hy1] at h1; simp at h1
    · rw [hx1, hy1] at h1; simp only [Option.map_some, Option.some.injEq] at h1
      cases hx2 : xs[i + 2]? <;> cases hy2 : ys[i + 2]?
      · rfl
      · rw [hx2, hy2] at h2; simp at h2
      · rw [hx2, hy2] at h2; simp at h2
      · rw [hx2, hy2] at h2; simp only [Option.map_some, Option.some.injEq] at h2
        simp [seedBounds_eq_of_sameRange h0 h1 h2]

private theorem takeWhile_overlaps_length_eq {core : Bar P} {xs ys : List (Seg P)}
    (h : SameRanges xs ys) :
    (xs.takeWhile (fun s => decide (overlaps core s.range))).length =
    (ys.takeWhile (fun s => decide (overlaps core s.range))).length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [SameRanges] at h
  | cons a ta ih =>
    cases ys with
    | nil => simp [SameRanges] at h
    | cons b tb =>
      simp only [SameRanges, List.map_cons, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      simp only [List.takeWhile_cons, hab]
      cases decide (overlaps core b.range)
      · rfl
      · simp only
        exact congrArg Nat.succ (ih hrest)

/-- 3. `extRun`（最大延伸长度）只读 `range`，在重标方向下恒不变。 -/
theorem extRun_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (start : Nat) :
    extRun xs start = extRun ys start := by
  unfold extRun
  have hd := sameRanges_drop h start
  cases hx : xs.drop start with
  | nil =>
    cases hy : ys.drop start with
    | nil => rfl
    | cons _ _ => rw [hx, hy] at hd; simp [SameRanges] at hd
  | cons a r1 =>
    cases hy : ys.drop start with
    | nil => rw [hx, hy] at hd; simp [SameRanges] at hd
    | cons a' r1' =>
      cases r1 with
      | nil =>
        cases r1' with
        | nil => rfl
        | cons _ _ => rw [hx, hy] at hd; simp [SameRanges] at hd
      | cons b r2 =>
        cases r1' with
        | nil => rw [hx, hy] at hd; simp [SameRanges] at hd
        | cons b' r2' =>
          cases r2 with
          | nil =>
            cases r2' with
            | nil => rfl
            | cons _ _ => rw [hx, hy] at hd; simp [SameRanges] at hd
          | cons c tail =>
            cases r2' with
            | nil => rw [hx, hy] at hd; simp [SameRanges] at hd
            | cons c' tail' =>
              rw [hx, hy] at hd
              simp only [SameRanges, List.map_cons, List.cons.injEq] at hd
              obtain ⟨ha, hb, hc, ht⟩ := hd
              have hsb := seedBounds_eq_of_sameRange ha hb hc
              simp only [hsb]
              split
              · rw [takeWhile_overlaps_length_eq ht]
              · rfl

private theorem foldl_zone_eq {xs ys : List (Seg P)} (h : SameRanges xs ys) (acc : CoreHull P) :
    xs.foldl (fun x s => ⟨x.core,
      ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
      le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc =
    ys.foldl (fun x s => ⟨x.core,
      ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
      le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc := by
  induction xs generalizing ys acc with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [SameRanges] at h
  | cons a ta ih =>
    cases ys with
    | nil => simp [SameRanges] at h
    | cons b tb =>
      simp only [SameRanges, List.map_cons, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      simp only [List.foldl_cons, hab]
      exact ih hrest _

private theorem all_overlaps_iff {core : Bar P} {xs ys : List (Seg P)} (h : SameRanges xs ys) :
    (∀ s ∈ xs, overlaps core s.range) ↔ (∀ s ∈ ys, overlaps core s.range) := by
  constructor
  · intro hx s hs
    have hr : s.range ∈ xs.map Seg.range := by rw [h]; exact List.mem_map_of_mem hs
    obtain ⟨t, ht, htr⟩ := List.mem_map.mp hr
    rw [← htr]; exact hx t ht
  · intro hy s hs
    have hr : s.range ∈ ys.map Seg.range := by rw [← h]; exact List.mem_map_of_mem hs
    obtain ⟨t, ht, htr⟩ := List.mem_map.mp hr
    rw [← htr]; exact hy t ht

private theorem bar_mk_eq {l1 h1 l2 h2 : P} {o1 : l1 ≤ h1} {o2 : l2 ≤ h2}
    (hl : l1 = l2) (hh : h1 = h2) :
    (⟨l1, h1, o1⟩ : Bar P) = ⟨l2, h2, o2⟩ := by
  subst hl; subst hh; rfl

private theorem coreHull_diag_eq {b1 b2 : Bar P} (h : b1 = b2) :
    (⟨b1, b1, le_refl _, le_refl _⟩ : CoreHull P) = ⟨b2, b2, le_refl _, le_refl _⟩ := by
  cases h; rfl

/-- 4. `Center.window?` 的存在性、起止边界、中枢核 `core` 以及全覆盖包络 `zone` 在重标方向下恒不变。 -/
theorem window_core_zone_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i j : Nat) :
    (Center.window? xs i j).map (fun z => (z.start, z.stop, z.core, z.zone)) =
    (Center.window? ys i j).map (fun z => (z.start, z.stop, z.core, z.zone)) := by
  unfold Center.window?
  rw [sameRanges_length h]
  by_cases hgt : j > ys.length
  · simp [hgt]
  · simp only [hgt, ↓reduceIte]
    have hex := sameRanges_extract h i j
    cases hx : xs.extract i j with
    | nil =>
      cases hy : ys.extract i j with
      | nil => rfl
      | cons _ _ => rw [hx, hy] at hex; simp [SameRanges] at hex
    | cons a r1 =>
      cases hy : ys.extract i j with
      | nil => rw [hx, hy] at hex; simp [SameRanges] at hex
      | cons a' r1' =>
        cases r1 with
        | nil =>
          cases r1' with
          | nil => rfl
          | cons _ _ => rw [hx, hy] at hex; simp [SameRanges] at hex
        | cons b r2 =>
          cases r1' with
          | nil => rw [hx, hy] at hex; simp [SameRanges] at hex
          | cons b' r2' =>
            cases r2 with
            | nil =>
              cases r2' with
              | nil => rfl
              | cons _ _ => rw [hx, hy] at hex; simp [SameRanges] at hex
            | cons c tail =>
              cases r2' with
              | nil => rw [hx, hy] at hex; simp [SameRanges] at hex
              | cons c' tail' =>
                rw [hx, hy] at hex
                simp only [SameRanges, List.map_cons, List.cons.injEq] at hex
                obtain ⟨ha, hb, hc, ht⟩ := hex
                have hsb := seedBounds_eq_of_sameRange ha hb hc
                have hsb1 : (Center.seedBounds a b c).1 = (Center.seedBounds a' b' c').1 :=
                  congrArg Prod.fst hsb
                have hsb2 : (Center.seedBounds a b c).2 = (Center.seedBounds a' b' c').2 :=
                  congrArg Prod.snd hsb
                have hlen_t : tail.length = tail'.length := sameRanges_length ht
                have hcov_sr : SameRanges (a :: b :: c :: tail) (a' :: b' :: c' :: tail') := by
                  simp [SameRanges, ha, hb, hc, ht]
                by_cases hk : (Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2
                · have hk' : (Center.seedBounds a' b' c').1 ≤ (Center.seedBounds a' b' c').2 :=
                    hsb1 ▸ hsb2 ▸ hk
                  have hcore_eq :
                      (⟨(Center.seedBounds a b c).1, (Center.seedBounds a b c).2, hk⟩ : Bar P) =
                      ⟨(Center.seedBounds a' b' c').1, (Center.seedBounds a' b' c').2, hk'⟩ :=
                    bar_mk_eq hsb1 hsb2
                  simp only [hk, hk', ↓reduceDIte]
                  split
                  · rename_i he
                    split
                    · rename_i he'
                      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
                      refine ⟨trivial, ?_, hcore_eq, ?_⟩
                      · simp [Center.stop, Center.cover, hlen_t]
                      · unfold Center.zone Center.cover Center.core
                        dsimp only
                        rw [coreHull_diag_eq hcore_eq]
                        exact foldl_zone_eq hcov_sr _
                    · rename_i he'
                      exfalso
                      apply he'
                      rw [← hcore_eq]
                      exact (all_overlaps_iff ht).mp he
                  · rename_i he
                    split
                    · rename_i he'
                      exfalso
                      apply he
                      rw [hcore_eq]
                      exact (all_overlaps_iff ht).mpr he'
                    · rfl
                · have hk' : ¬ (Center.seedBounds a' b' c').1 ≤ (Center.seedBounds a' b' c').2 :=
                    hsb1 ▸ hsb2 ▸ hk
                  simp only [hk, hk', ↓reduceDIte, Option.map_none]

theorem window_isSome_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i j : Nat) :
    (Center.window? xs i j).isSome = (Center.window? ys i j).isSome := by
  have hw := window_core_zone_eq_of_sameRanges h i j
  cases h1 : Center.window? xs i j <;> cases h2 : Center.window? ys i j <;> simp_all

/-- 5. `firstSeedFrom` 在重标方向下恒不变。 -/
theorem firstSeedFrom_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (start : Nat) :
    firstSeedFrom xs start = firstSeedFrom ys start := by
  unfold firstSeedFrom
  rw [sameRanges_length h]
  congr 1
  funext n
  exact window_isSome_eq_of_sameRanges h n (n + 3)

/-- 6. `extendsWith`、`leavesUp`、`leavesDown` 只读核与段区间，与段方向无关。 -/
theorem extends_leaves_eq_of_sameRange {z1 z2 : Center P} {s1 s2 : Seg P}
    (hc : z1.core = z2.core) (hr : s1.range = s2.range) :
    (z1.extendsWith s1 ↔ z2.extendsWith s2) ∧
    (z1.leavesUp s1 ↔ z2.leavesUp s2) ∧
    (z1.leavesDown s1 ↔ z2.leavesDown s2) := by
  simp [Center.extendsWith, Center.leavesUp, Center.leavesDown, hc, hr]

private theorem coarsen_range_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys)
    (i j : Nat) (dir : CoarseDirPolicy) :
    (BlockRule.coarsen xs i j dir).map Seg.range = (BlockRule.coarsen ys i j dir).map Seg.range := by
  unfold BlockRule.coarsen
  rw [sameRanges_length h]
  by_cases hbd : i < j ∧ j ≤ ys.length
  · simp only [hbd]
    have hex := sameRanges_extract h i j
    cases hx : xs.extract i j with
    | nil =>
      cases hy : ys.extract i j with
      | nil => rfl
      | cons _ _ => rw [hx, hy] at hex; simp [SameRanges] at hex
    | cons a ta =>
      cases hy : ys.extract i j with
      | nil => rw [hx, hy] at hex; simp [SameRanges] at hex
      | cons b tb =>
        rw [hx, hy] at hex
        simp only [SameRanges, List.map_cons, List.cons.injEq] at hex
        simp [hex.1, hex.2]
  · simp [hbd]

/-- 7. `nineAt` 在重标方向下恒不变。 -/
theorem nineAt_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i : Nat) :
    nineAt xs i = nineAt ys i := by
  unfold nineAt
  dsimp only
  rw [window_isSome_eq_of_sameRanges h i (i + 9)]
  have h1 := coarsen_range_eq_of_sameRanges h i (i + 3) .firstSegment
  have h2 := coarsen_range_eq_of_sameRanges h (i + 3) (i + 6) .firstSegment
  have h3 := coarsen_range_eq_of_sameRanges h (i + 6) (i + 9) .firstSegment
  cases ca : BlockRule.coarsen xs i (i + 3) .firstSegment <;>
  cases ca' : BlockRule.coarsen ys i (i + 3) .firstSegment
  · rfl
  · rw [ca, ca'] at h1; simp at h1
  · rw [ca, ca'] at h1; simp at h1
  · rw [ca, ca'] at h1; simp only [Option.map_some, Option.some.injEq] at h1
    cases cb : BlockRule.coarsen xs (i + 3) (i + 6) .firstSegment <;>
    cases cb' : BlockRule.coarsen ys (i + 3) (i + 6) .firstSegment
    · rfl
    · rw [cb, cb'] at h2; simp at h2
    · rw [cb, cb'] at h2; simp at h2
    · rw [cb, cb'] at h2; simp only [Option.map_some, Option.some.injEq] at h2
      cases cc : BlockRule.coarsen xs (i + 6) (i + 9) .firstSegment <;>
      cases cc' : BlockRule.coarsen ys (i + 6) (i + 9) .firstSegment
      · rfl
      · rw [cc, cc'] at h3; simp at h3
      · rw [cc, cc'] at h3; simp at h3
      · rw [cc, cc'] at h3; simp only [Option.map_some, Option.some.injEq] at h3
        simp [h1, h2, h3]

/-- 8. `blockExtWithin` 在重标方向下恒不变。 -/
theorem blockExtWithin_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (bound : Nat) :
    blockExtWithin bound xs = blockExtWithin bound ys := by
  unfold blockExtWithin
  rw [sameRanges_length h]
  congr 1
  funext s
  rw [extRun_eq_of_sameRanges h s]

/-- 9. `phaseAt` 在固定中枢起止核与段区间下不直接读取 `Seg.dir`。 -/
theorem phaseAt_eq_of_sameRanges {d1 d2 : Decomposition P}
    (hr : SameRanges d1.steps d2.steps)
    (horig : d1.origin = d2.origin)
    (hrec : ∀ cut, (d1.recent d1.origin cut).map (fun z => (z.stop, z.core)) =
                   (d2.recent d2.origin cut).map (fun z => (z.stop, z.core)))
    (cut : Nat) :
    phaseAt d1 cut = phaseAt d2 cut := by
  unfold phaseAt
  have hrc := hrec cut
  have hlen := sameRanges_length hr
  by_cases hbd : cut < d1.origin || d1.steps.length < cut
  · have hbd' : cut < d2.origin || d2.steps.length < cut := by rw [← horig, ← hlen]; exact hbd
    simp [hbd, hbd']
  · have hbd' : ¬ (cut < d2.origin || d2.steps.length < cut) := by rw [← horig, ← hlen]; exact hbd
    simp only [hbd, hbd', Bool.false_eq_true, ↓reduceIte]
    cases r1 : d1.recent d1.origin cut <;> cases r2 : d2.recent d2.origin cut
    · rfl
    · rw [r1, r2] at hrc; simp at hrc
    · rw [r1, r2] at hrc; simp at hrc
    · rename_i z1 z2
      rw [r1, r2] at hrc
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrc
      obtain ⟨hstop, hcore⟩ := hrc
      dsimp only
      rw [hstop]
      split
      · rfl
      · have hs := sameRanges_getElem? hr (cut - 1)
        cases s1 : d1.steps[cut - 1]? <;> cases s2 : d2.steps[cut - 1]?
        · rfl
        · rw [s1, s2] at hs; simp at hs
        · rw [s1, s2] at hs; simp at hs
        · rename_i a b
          rw [s1, s2] at hs
          simp only [Option.map_some, Option.some.injEq] at hs
          simp [Center.extendsWith, hcore, hs]

private theorem takeWhile_centers_getLast?_eq {cs1 cs2 : List (Center ℚ)} {st : Nat}
    (h : cs1.map (fun p => (p.start, p.stop)) = cs2.map (fun p => (p.start, p.stop))) :
    ((cs1.takeWhile (fun p => p.start < st)).getLast?).map (fun p => (p.start, p.stop)) =
    ((cs2.takeWhile (fun p => p.start < st)).getLast?).map (fun p => (p.start, p.stop)) := by
  have htw : (cs1.takeWhile (fun p => p.start < st)).map (fun p => (p.start, p.stop)) =
             (cs2.takeWhile (fun p => p.start < st)).map (fun p => (p.start, p.stop)) := by
    induction cs1 generalizing cs2 with
    | nil =>
      cases cs2 with
      | nil => rfl
      | cons _ _ => simp at h
    | cons a ta ih =>
      cases cs2 with
      | nil => simp at h
      | cons b tb =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨hst, hsp⟩, hrest⟩ := h
        simp only [List.takeWhile_cons, hst]
        cases decide (b.start < st)
        · rfl
        · simp [hst, hsp, ih hrest]
  have hgl := congrArg List.getLast? htw
  simpa [List.getLast?_map] using hgl

/-- 10. `divJudge` 读取 `d.closingDir?`（底层末段方向）与来源跨度，不直接读取上层 `Seg.dir`。 -/
theorem divJudge_eq_of_sameSources_closing (recipe : ForceRecipe) (mode : ForceCompareMode)
    (h : List ℚ) (d1 d2 : Decomposition ℚ) (z1 z2 : Center ℚ) (i j : Nat)
    (hsrc : d1.steps.map Seg.source = d2.steps.map Seg.source)
    (hclose : d1.closingDir? j = d2.closingDir? j)
    (hcs : d1.ledger.centers.map (fun p => (p.start, p.stop)) =
           d2.ledger.centers.map (fun p => (p.start, p.stop)))
    (hzs : z1.start = z2.start) (hzp : z1.stop = z2.stop)
    (hzc : z1.core = z2.core)
    (hzcov : z1.cover.map Seg.source = z2.cover.map Seg.source) :
    divJudge recipe mode h d1 z1 i j = divJudge recipe mode h d2 z2 i j := by
  have hgetSrc : ∀ (k : Nat), (d1.steps[k]?).map (Seg.source (P := ℚ)) = (d2.steps[k]?).map (Seg.source (P := ℚ)) := by
    intro k
    have := congrArg (fun l : List Span => l[k]?) hsrc
    simpa [List.getElem?_map] using this
  have hcovSpan :
      (z1.b :: z1.c :: z1.more).foldl (fun raw seg => raw.join seg.source) z1.a.source =
      (z2.b :: z2.c :: z2.more).foldl (fun raw seg => raw.join seg.source) z2.a.source := by
    have hfold : ∀ (l1 l2 : List (Seg ℚ)) (acc : Span),
        l1.map Seg.source = l2.map Seg.source →
        l1.foldl (fun raw seg => raw.join seg.source) acc =
        l2.foldl (fun raw seg => raw.join seg.source) acc := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 acc hm; cases l2 with | nil => rfl | cons _ _ => simp at hm
      | cons a ta ih =>
        intro l2 acc hm
        cases l2 with
        | nil => simp at hm
        | cons b tb =>
          simp only [List.map_cons, List.cons.injEq] at hm
          simp only [List.foldl_cons, hm.1]
          exact ih tb _ hm.2
    simp only [Center.cover, List.map_cons, List.cons.injEq] at hzcov
    obtain ⟨ha, hb, hc, hm⟩ := hzcov
    rw [ha]
    exact hfold (z1.b :: z1.c :: z1.more) (z2.b :: z2.c :: z2.more) z2.a.source (by simp [hb, hc, hm])
  unfold divJudge
  have hcj := hgetSrc j
  cases hs1 : d1.steps[j]? <;> cases hs2 : d2.steps[j]?
  · rfl
  · rw [hs1, hs2] at hcj; simp at hcj
  · rw [hs1, hs2] at hcj; simp at hcj
  · rename_i cSeg1 cSeg2
    rw [hs1, hs2] at hcj
    simp only [Option.map_some, Option.some.injEq] at hcj
    simp only [Id.run, hclose, hzp]
    cases hc : d2.closingDir? j with
    | none => rfl
    | some side =>
      by_cases hlt : j < z2.stop
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hprev := takeWhile_centers_getLast?_eq (st := z2.start) hcs
        rw [hzs]
        cases hp1 : (d1.ledger.centers.takeWhile (fun p => p.start < z2.start)).getLast? <;>
        cases hp2 : (d2.ledger.centers.takeWhile (fun p => p.start < z2.start)).getLast?
        · rfl
        · rw [hp1, hp2] at hprev; simp at hprev
        · rw [hp1, hp2] at hprev; simp at hprev
        · rename_i prev1 prev2
          rw [hp1, hp2] at hprev
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hprev
          obtain ⟨_, hpsp⟩ := hprev
          have hczs := hgetSrc z2.stop
          have hcs_eq :
              (d1.steps[z2.stop]?).map (fun s : Seg ℚ => s.source.first) =
              (d2.steps[z2.stop]?).map (fun s : Seg ℚ => s.source.first) := by
            cases hq1 : d1.steps[z2.stop]? <;> cases hq2 : d2.steps[z2.stop]? <;>
              rw [hq1, hq2] at hczs <;> simp_all
          simp only [hcs_eq, hcj]
          cases (d2.steps[z2.stop]?).map (fun s : Seg ℚ => s.source.first) with
          | none => rfl
          | some cStart =>
            dsimp only
            cases DivGeometry.span? cStart cSeg2.source.last with
            | none => rfl
            | some c =>
              dsimp only
              have htw : DivGeometry.trendWindowOfDecomp? d1 prev1 z1 c =
                         DivGeometry.trendWindowOfDecomp? d2 prev2 z2 c := by
                unfold DivGeometry.trendWindowOfDecomp?
                rw [hpsp, hzs]
                by_cases hlt2 : prev2.stop < z2.start
                · simp only [hlt2, guard, ↓reduceIte, bind, Option.bind]
                  have hf := hgetSrc prev2.stop
                  have hl := hgetSrc (z2.start - 1)
                  cases hf1 : d1.steps[prev2.stop]? <;> cases hf2 : d2.steps[prev2.stop]?
                  · rfl
                  · rw [hf1, hf2] at hf; simp at hf
                  · rw [hf1, hf2] at hf; simp at hf
                  · rw [hf1, hf2] at hf; simp only [Option.map_some, Option.some.injEq] at hf
                    cases hl1 : d1.steps[z2.start - 1]? <;> cases hl2 : d2.steps[z2.start - 1]?
                    · rfl
                    · rw [hl1, hl2] at hl; simp at hl
                    · rw [hl1, hl2] at hl; simp at hl
                    · rw [hl1, hl2] at hl; simp only [Option.map_some, Option.some.injEq] at hl
                      simp only [hf, hl]
                      cases DivGeometry.span? _ _ with
                      | none => rfl
                      | some b =>
                        unfold DivGeometry.window?
                        simp [hcovSpan, hzc]
                · simp [hlt2, guard]
              rw [htw]

end DirectionInvariantConsumers

section StructuralConflict

universe u
variable {P : Type u} [LinearOrder P]

/-- 逆向块在现行 `.firstSegment` 方向标签下，不存在绑定真实首尾价的 `DirectedEndpoints`；
    按真实净方向 `relabelSegNet` 改标后，则恒存在绑定真实首尾价的 `DirectedEndpoints`。 -/
theorem reversed_block_directedEndpoints_conflict {xs : List (Seg P)} {i j : Nat} {u : Seg P}
    (hc : BlockRule.coarsen xs i j .firstSegment = some u)
    (hrev : isReversedBlock xs i j = true) :
    ∃ (d : Dir) (p0 pn : P),
      blockRealEndpoints? xs i j = some (d, p0, pn) ∧
      (∀ ep : DirectedEndpoints u, ¬ (ep.entry = p0 ∧ ep.exit = pn)) ∧
      (∃ ep : DirectedEndpoints (relabelSegNet xs i j u), ep.entry = p0 ∧ ep.exit = pn) := by
  obtain ⟨hij, hjlen, hi, hj1, hudir, _, hflo, hfhi, hllo, hlhi⟩ := coarsen_spec hc
  have hreal : blockRealEndpoints? xs i j =
      some ((xs[i]'hi).dir, (xs[i]'hi).zigStart, (xs[j - 1]'hj1).zigEnd) := by
    unfold blockRealEndpoints?
    simp [hij, hjlen, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj1]
  refine ⟨(xs[i]'hi).dir, (xs[i]'hi).zigStart, (xs[j - 1]'hj1).zigEnd, hreal, ?_, ?_⟩
  · intro ep ⟨hent, hext⟩
    have hdir := ep.directed
    rw [hudir, hent, hext] at hdir
    unfold isReversedBlock at hrev
    rw [hreal] at hrev
    cases hd : (xs[i]'hi).dir
    · rw [hd] at hdir hrev
      exact not_lt_of_ge hdir (of_decide_eq_true hrev)
    · rw [hd] at hdir hrev
      exact not_lt_of_ge hdir (of_decide_eq_true hrev)
  · have hp0_in : u.range.lo ≤ (xs[i]'hi).zigStart ∧ (xs[i]'hi).zigStart ≤ u.range.hi := by
      cases hd : (xs[i]'hi).dir
      · simp only [Seg.zigStart, hd]
        exact ⟨hflo, le_trans (xs[i]'hi).range.ordered hfhi⟩
      · simp only [Seg.zigStart, hd]
        exact ⟨le_trans hflo (xs[i]'hi).range.ordered, hfhi⟩
    have hpn_in : u.range.lo ≤ (xs[j - 1]'hj1).zigEnd ∧ (xs[j - 1]'hj1).zigEnd ≤ u.range.hi := by
      cases hd : (xs[j - 1]'hj1).dir
      · simp only [Seg.zigEnd, hd]
        exact ⟨le_trans hllo (xs[j - 1]'hj1).range.ordered, hlhi⟩
      · simp only [Seg.zigEnd, hd]
        exact ⟨hllo, le_trans (xs[j - 1]'hj1).range.ordered hlhi⟩
    have hnet_eq : relabelSegNet xs i j u =
        ⟨netDirOf (xs[i]'hi).dir (xs[i]'hi).zigStart (xs[j - 1]'hj1).zigEnd, u.range, u.source⟩ := by
      unfold relabelSegNet; rw [hreal]
    rw [hnet_eq]
    refine ⟨⟨(xs[i]'hi).zigStart, (xs[j - 1]'hj1).zigEnd, hp0_in, hpn_in, ?_⟩, rfl, rfl⟩
    unfold netDirOf
    by_cases h1 : (xs[i]'hi).zigStart < (xs[j - 1]'hj1).zigEnd
    · simp [h1, le_of_lt h1]
    · by_cases h2 : (xs[j - 1]'hj1).zigEnd < (xs[i]'hi).zigStart
      · simp [h1, h2, le_of_lt h2]
      · have heq : (xs[i]'hi).zigStart = (xs[j - 1]'hj1).zigEnd :=
          le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        cases (xs[i]'hi).dir <;> simp [heq]

end StructuralConflict

section ConsumerWitnesses

universe u

/-- 将 `Nat` 价格段列经由保序嵌入 `Nat → ℚ` 映射为 `Seg ℚ`。 -/
def natToRatEmb : OrderEmb Nat ℚ := ⟨Nat.cast, fun _ _ => Rat.natCast_le_natCast⟩

/-- 用凸包有向端点为任意段构造满足 `DirectedEndpoints` 的辅助证书。 -/
def hullEndpoints {P : Type u} [LinearOrder P] (s : Seg P) : DirectedEndpoints s where
  entry := s.zigStart
  exit := s.zigEnd
  entryInside := by cases hd : s.dir <;> simp [Seg.zigStart, hd, s.range.ordered]
  exitInside := by cases hd : s.dir <;> simp [Seg.zigEnd, hd, s.range.ordered]
  directed := by cases hd : s.dir <;> simp [Seg.zigStart, Seg.zigEnd, hd, s.range.ordered]

/-! ### 见证 A1：`Center.zSegs` 与 `Center.zZone`（默认九段 11 段 + 无上限 14 段） -/

def psA1_C9 : List Nat := [5, 6, 1, 9, 8, 11, 2, 6, 3, 4, 0, 1]

def zigA1_C9 : Zigzag Nat :=
  mkZigzagNat psA1_C9 (by decide +kernel) (by decide +kernel)

def c0A1_C9 : CutChain zigA1_C9.val.items.length :=
  mkCutChain _ [0, 3, 6, 10] (by decide) (by decide) (by decide)

def towerA1_C9 : LevelTower rCarryNine .firstSegment zigA1_C9.val :=
  mkTower1 rCarryNine zigA1_C9.val c0A1_C9 rfl (by decide +kernel)

def ysA1_C9 : List (Seg Nat) := (level1Of towerA1_C9).getD []
def ysA1_C9Net : List (Seg Nat) := relabelStageNet zigA1_C9.val.items c0A1_C9.marks ysA1_C9
def zA1_C9Curr : Center Nat := (Center.window? ysA1_C9 0 3).get (by decide +kernel)
def zA1_C9Net : Center Nat := (Center.window? ysA1_C9Net 0 3).get (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- 默认九段 11 段真实规范塔见证：`zSegs` 与 `zZone` 因逆向块 `[6, 10)` 改变。
    现行：`zSegs` 长度 2，`zZone.hull = [0, 9]`；净方向：`zSegs` 长度 1，`zZone.hull = [1, 9]`。 -/
theorem wit_A1_C9_zSegs_zZone :
    StrictSegs zigA1_C9.val.items ∧
    ValidDecomp towerA1_C9 = true ∧
    IsLocalCanonical towerA1_C9 = true ∧
    isReversedBlock zigA1_C9.val.items 6 10 = true ∧
    zA1_C9Curr.zSegs.length = 2 ∧
    zA1_C9Net.zSegs.length = 1 ∧
    zA1_C9Curr.zZone.hull.lo = 0 ∧ zA1_C9Curr.zZone.hull.hi = 9 ∧
    zA1_C9Net.zZone.hull.lo = 1 ∧ zA1_C9Net.zZone.hull.hi = 9 ∧
    zA1_C9Curr.zZone.hull ≠ zA1_C9Net.zZone.hull := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 无上限 14 段真实规范塔见证：`zSegs` 与 `zZone` 因逆向块改变。 -/
def psA1_NC : List Nat := [5, 8, 7, 8, 3, 6, 1, 4, 1, 2, 0, 3, 1, 8, 6]

def zigA1_NC : Zigzag Nat :=
  mkZigzagNat psA1_NC (by decide +kernel) (by decide +kernel)

def c0A1_NC : CutChain zigA1_NC.val.items.length :=
  mkCutChain _ [0, 4, 8, 13] (by decide) (by decide) (by decide)

def towerA1_NC : LevelTower rNoCap .firstSegment zigA1_NC.val :=
  mkTower1 rNoCap zigA1_NC.val c0A1_NC rfl (by decide +kernel)

def ysA1_NC : List (Seg Nat) := (level1Of towerA1_NC).getD []
def ysA1_NCNet : List (Seg Nat) := relabelStageNet zigA1_NC.val.items c0A1_NC.marks ysA1_NC
def zA1_NCCurr : Center Nat := (Center.window? ysA1_NC 0 3).get (by decide +kernel)
def zA1_NCNet : Center Nat := (Center.window? ysA1_NCNet 0 3).get (by decide +kernel)

set_option maxHeartbeats 8000000 in
theorem wit_A1_NC_zSegs_zZone :
    StrictSegs zigA1_NC.val.items ∧
    ValidDecomp towerA1_NC = true ∧
    IsLocalCanonical towerA1_NC = true ∧
    isReversedBlock zigA1_NC.val.items 0 4 = true ∧
    isReversedBlock zigA1_NC.val.items 4 8 = true ∧
    zA1_NCCurr.zSegs.length = 3 ∧
    zA1_NCNet.zSegs.length = 2 ∧
    zA1_NCCurr.zZone.hull.lo = 0 ∧ zA1_NCCurr.zZone.hull.hi = 8 ∧
    zA1_NCNet.zZone.hull.lo = 1 ∧ zA1_NCNet.zZone.hull.hi = 8 ∧
    zA1_NCCurr.zZone.hull ≠ zA1_NCNet.zZone.hull := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### 见证 A2：`expandsWith`、`relPos`、`classifyTrend`（默认九段 27 段双中枢真实规范塔） -/

def psA2_C9 : List Nat :=
  [0, 16, 4, 24, 20, 22, 12, 16, 14, 48, 6, 8, 2, 10, 9, 34, 30, 38,
   35, 40, 30, 34, 31, 44, 38, 40, 30, 32]

def zigA2_C9 : Zigzag Nat :=
  mkZigzagNat psA2_C9 (by decide +kernel) (by decide +kernel)

def c0A2_C9 : CutChain zigA2_C9.val.items.length :=
  mkCutChain _ [0, 3, 6, 10, 13, 17, 20, 23, 26] (by decide) (by decide) (by decide)

def c1A2_C9 : CutChain zigA2_C9.val.items.length :=
  mkCutChain _ [0, 10] (by decide) (by decide) (by decide)

def towerA2_C9 : LevelTower rCarryNine .firstSegment zigA2_C9.val :=
  mkTower2 rCarryNine zigA2_C9.val c0A2_C9 c1A2_C9 (by decide) rfl rfl (by decide +kernel)

def ysA2 : List (Seg Nat) := (level1Of towerA2_C9).getD []
def ysA2Net : List (Seg Nat) := relabelStageNet zigA2_C9.val.items c0A2_C9.marks ysA2

def z1A2Curr : Center Nat := (Center.window? ysA2 0 3).get (by decide +kernel)
def z2A2Curr : Center Nat := (Center.window? ysA2 5 8).get (by decide +kernel)
def z1A2Net : Center Nat := (Center.window? ysA2Net 0 3).get (by decide +kernel)
def z2A2Net : Center Nat := (Center.window? ysA2Net 5 8).get (by decide +kernel)

def finA2Curr : Finished ysA2 :=
  ⟨0, 8, by decide +kernel, [z1A2Curr, z2A2Curr], by decide +kernel, by decide +kernel, by decide +kernel⟩

def finA2Net : Finished ysA2Net :=
  ⟨0, 8, by decide +kernel, [z1A2Net, z2A2Net], by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 12000000 in
/-- 默认九段 27 段双中枢真实规范塔见证：逆向块 `[6, 10)` 使中枢 `z1` 的教义外缘由 `[0, 24]` 扩成 `[0, 48]`，
    把「上涨趋势」（`classifyTrend = some .uptrend`、`relPos = .separatedUp`、`expandsWith = false`）
    改判为「中枢扩展 / 非趋势」（`classifyTrend = none`、`relPos = .expansionUp`、`expandsWith = true`）。 -/
theorem wit_A2_C9_expands_classifyTrend :
    StrictSegs zigA2_C9.val.items ∧
    ValidDecomp towerA2_C9 = true ∧
    IsLocalCanonical towerA2_C9 = true ∧
    isReversedBlock zigA2_C9.val.items 6 10 = true ∧
    z1A2Curr.zZone.hull.lo = 0 ∧ z1A2Curr.zZone.hull.hi = 48 ∧
    z1A2Net.zZone.hull.lo = 0 ∧ z1A2Net.zZone.hull.hi = 24 ∧
    relPos z1A2Curr.zZone z2A2Curr.zZone = .expansionUp ∧
    relPos z1A2Net.zZone z2A2Net.zZone = .separatedUp ∧
    expandsWith z1A2Curr z2A2Curr = true ∧
    expandsWith z1A2Net z2A2Net = false ∧
    classifyTrend finA2Curr = none ∧
    classifyTrend finA2Net = some .uptrend := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-! ### 见证 A3：离开方向、第三类买卖点、在线扫描与第 1 层切块（默认九段 23 段 + 无上限 26 段） -/

def psA3_C9 : List Nat :=
  [3, 1, 8, 0, 6, 0, 10, 6, 8, 2, 3, 2, 5, 4, 6, 0, 1, 0, 8, 7, 10, 8, 10, 9]

def zigA3_C9 : Zigzag Nat :=
  mkZigzagNat psA3_C9 (by decide +kernel) (by decide +kernel)

def c0A3_C9 : CutChain zigA3_C9.val.items.length :=
  mkCutChain _ [0, 9, 12, 15, 18, 22] (by decide) (by decide) (by decide)

def c1A3_C9 : CutChain zigA3_C9.val.items.length :=
  mkCutChain _ [0, 18] (by decide) (by decide) (by decide)

def towerA3_C9 : LevelTower rCarryNine .firstSegment zigA3_C9.val :=
  mkTower2 rCarryNine zigA3_C9.val c0A3_C9 c1A3_C9 (by decide) rfl rfl (by decide +kernel)

def ysA3 : List (Seg Nat) := (level1Of towerA3_C9).getD []
def ysA3Net : List (Seg Nat) := relabelStageNet zigA3_C9.val.items c0A3_C9.marks ysA3
def zA3Curr : Center Nat := (Center.window? ysA3 0 4).get (by decide +kernel)
def zA3Net : Center Nat := (Center.window? ysA3Net 0 4).get (by decide +kernel)

set_option maxHeartbeats 12000000 in
/-- 默认九段 23 段真实规范塔见证：第 1 层第 4 段 `[18, 22)` 实际由 8 涨到 10，因首段向下被标为 `.down`，
    被误判为中枢 `[0, 4)`（核 `[2, 5]`）的向上第三类买点回试段：
    现行下 `thirdBuyEvent / thirdAt / departureIndex? / destroyed / firstBreakOrExpand? /
    firstOnlineBreakOrExpand? / BreakoutRetest / noCapRule` 均为真/有值，净方向下全为假/无值。 -/
theorem wit_A3_C9_thirdBreak_and_online :
    StrictSegs zigA3_C9.val.items ∧
    ValidDecomp towerA3_C9 = true ∧
    IsLocalCanonical towerA3_C9 = true ∧
    isReversedBlock zigA3_C9.val.items 18 22 = true ∧
    zA3Curr.thirdAt .up ysA3 3 = true ∧
    zA3Net.thirdAt .up ysA3Net 3 = false ∧
    zA3Curr.departureIndex? .up ysA3 = some 3 ∧
    zA3Net.departureIndex? .up ysA3Net = none ∧
    zA3Curr.destroyed ysA3 = true ∧
    zA3Net.destroyed ysA3Net = false ∧
    firstBreakOrExpand? ysA3 0 false = some (4, false) ∧
    firstBreakOrExpand? ysA3Net 0 false = none ∧
    firstOnlineBreakOrExpand? ysA3 0 false = some (4, false) ∧
    firstOnlineBreakOrExpand? ysA3Net 0 false = none ∧
    rNoCap.rank 1 ysA3 [] 0 4 = some 0 ∧
    rNoCap.rank 1 ysA3Net [] 0 4 = none ∧
    BreakoutRetest .up zA3Curr.core ysA3 5 (fun _ => some (2, 8)) false true = true ∧
    BreakoutRetest .up zA3Net.core ysA3Net 5 (fun _ => some (2, 8)) false true = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- 无上限 26 段真实规范塔见证：第 1 层回试逆向块翻转 `thirdAt`、`departureIndex?`、`destroyed`、`firstOnlineBreakOrExpand?`。 -/
def psA3_NC : List Nat :=
  [11, 10, 11, 8, 10, 8, 9, 6, 8, 2, 6, 5, 6, 5, 7, 5, 11, 10, 11, 7, 10, 3, 6, 0, 5, 0, 1]

def zigA3_NC : Zigzag Nat :=
  mkZigzagNat psA3_NC (by decide +kernel) (by decide +kernel)

def c0A3_NC : CutChain zigA3_NC.val.items.length :=
  mkCutChain _ [0, 5, 9, 16, 21, 25] (by decide) (by decide) (by decide)

def c1A3_NC : CutChain zigA3_NC.val.items.length :=
  mkCutChain _ [0, 21] (by decide) (by decide) (by decide)

def towerA3_NC : LevelTower rNoCap .firstSegment zigA3_NC.val :=
  mkTower2 rNoCap zigA3_NC.val c0A3_NC c1A3_NC (by decide) rfl rfl (by decide +kernel)

def ysA3_NC : List (Seg Nat) := (level1Of towerA3_NC).getD []
def ysA3_NCNet : List (Seg Nat) := relabelStageNet zigA3_NC.val.items c0A3_NC.marks ysA3_NC
def zA3_NCCurr : Center Nat := (Center.window? ysA3_NC 0 4).get (by decide +kernel)
def zA3_NCNet : Center Nat := (Center.window? ysA3_NCNet 0 4).get (by decide +kernel)

set_option maxHeartbeats 12000000 in
theorem wit_A3_NC_thirdBreak_and_online :
    StrictSegs zigA3_NC.val.items ∧
    ValidDecomp towerA3_NC = true ∧
    IsLocalCanonical towerA3_NC = true ∧
    isReversedBlock zigA3_NC.val.items 21 25 = true ∧
    zA3_NCCurr.departureIndex? .down ysA3_NC = some 3 ∧
    zA3_NCNet.departureIndex? .down ysA3_NCNet = none ∧
    zA3_NCCurr.destroyed ysA3_NC = true ∧
    zA3_NCNet.destroyed ysA3_NCNet = false ∧
    firstOnlineBreakOrExpand? ysA3_NC 0 false = some (4, false) ∧
    firstOnlineBreakOrExpand? ysA3_NCNet 0 false = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-! ### 见证 A4：买卖点谓词与背驰/动力学消费者（`thirdGeometry / isThirdBuy`、`oscillationPoint`、
    `firstPoint / isFirstSell`、`secondStrength? / isSecondSell`、`ForceWindow.ofDecomp?`、
    `DivGeometry.trendSide`、`DivGeometry.leaveAt`） -/

/-- 单中枢单层 `Decomposition` 构造器（marks = `[0]`，凸包端点）。 -/
def mkSingleCenterDecomp {P : Type} [LinearOrder P] (xs : List (Seg P)) (z : Center P)
    (hact : z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) : Decomposition P where
  depth := 1
  rule := rCarryNine
  steps := xs
  marks := [0]
  ledger := {
    validMarks := ⟨by decide, by decide, by intro j hj; simp at hj; subst hj; exact Nat.zero_le _⟩
    price := fun i => hullEndpoints xs[i.val]
    legal := by intro p hp; simp at hp
    completed := []
    aligned := rfl
    centers := [z]
    chronological := by simp
    actual := by intro w hw; simp at hw; subst hw; exact hact
    respectsCuts := by
      intro w hw j hj; simp at hw hj; subst hw; subst hj; left; exact Nat.zero_le _
    accounts := by intro b hb; simp at hb
    origin := 0
    originBounded := Nat.zero_le _
  }
  closingDir? := fun i => xs[i]?.map Seg.dir
  closingAtBase := by intro h; cases h

def dA3Curr : Decomposition Nat := mkSingleCenterDecomp ysA3 zA3Curr (by decide +kernel)
def dA3Net : Decomposition Nat := mkSingleCenterDecomp ysA3Net zA3Net (by decide +kernel)
def dA1Curr : Decomposition Nat := mkSingleCenterDecomp ysA1_C9 zA1_C9Curr (by decide +kernel)
def dA1Net : Decomposition Nat := mkSingleCenterDecomp ysA1_C9Net zA1_C9Net (by decide +kernel)

/-- 在真实规范塔 `towerA3_C9` 第 1 层验证 `thirdGeometry` 与 `isThirdBuy` 翻转，
    并在 `towerA1_C9` 第 1 层中枢第 2 段验证 `isOscillationBuy / isOscillationSell` 翻转。 -/
theorem wit_A4_thirdPoint_and_oscillation :
    thirdGeometry dA3Curr .up 5 = true ∧
    thirdGeometry dA3Net .up 5 = false ∧
    isThirdBuy dA3Curr 5 = true ∧
    isThirdBuy dA3Net 5 = false ∧
    isOscillationBuy dA1Curr 3 = false ∧
    isOscillationBuy dA1Net 3 = true ∧
    isOscillationSell dA1Curr 3 = true ∧
    isOscillationSell dA1Net 3 = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 36 段双中枢 + 离开/反弹/回试真实规范塔，验证 `isFirstSell`、`secondStrength?`、`isSecondSell`、
    `DivGeometry.trendSide`、`ForceWindow.ofDecomp?`、`DivGeometry.leaveAt`。 -/
def psA4_Full : List Nat :=
  [0, 16, 4, 24, 20, 22, 12, 16, 14, 48, 6, 8, 2, 10, 9, 34, 30, 38,
   35, 40, 30, 34, 31, 44, 38, 40, 30, 34, 31, 54, 48, 50, 42, 44, 43, 47, 46]

def zigA4_Full : Zigzag Nat :=
  mkZigzagNat psA4_Full (by decide +kernel) (by decide +kernel)

def c0A4_Full : CutChain zigA4_Full.val.items.length :=
  mkCutChain _ [0, 3, 6, 10, 13, 17, 20, 23, 26, 29, 32, 35] (by decide) (by decide) (by decide)

def c1A4_Full : CutChain zigA4_Full.val.items.length :=
  mkCutChain _ [0, 10, 29] (by decide) (by decide) (by decide)

def towerA4_Full : LevelTower rCarryNine .firstSegment zigA4_Full.val :=
  mkTower2 rCarryNine zigA4_Full.val c0A4_Full c1A4_Full (by decide) rfl rfl (by decide +kernel)

def ysA4 : List (Seg Nat) := (level1Of towerA4_Full).getD []
def ysA4Net : List (Seg Nat) := relabelStageNet zigA4_Full.val.items c0A4_Full.marks ysA4

def z1A4Curr : Center Nat := (Center.window? ysA4 0 3).get (by decide +kernel)
def z2A4Curr : Center Nat := (Center.window? ysA4 5 8).get (by decide +kernel)
def z1A4Net : Center Nat := (Center.window? ysA4Net 0 3).get (by decide +kernel)
def z2A4Net : Center Nat := (Center.window? ysA4Net 5 8).get (by decide +kernel)

def finA4Curr : Finished ysA4 :=
  ⟨0, 9, by decide +kernel, [z1A4Curr, z2A4Curr], by decide +kernel, by decide +kernel, by decide +kernel⟩

def finA4Net : Finished ysA4Net :=
  ⟨0, 9, by decide +kernel, [z1A4Net, z2A4Net], by decide +kernel, by decide +kernel, by decide +kernel⟩

def anyBlockRule : BlockRule.{0} where
  rank _ _ _ _ _ := some 0
  confirmed _ _ _ _ _ := false

def mkTwoCenterDecomp (xs : List (Seg Nat)) (z1 z2 : Center Nat) (fin : Finished xs)
    (h1 : z1.stop ≤ xs.length ∧ xs.extract z1.start z1.stop = z1.cover)
    (h2 : z2.stop ≤ xs.length ∧ xs.extract z2.start z2.stop = z2.cover)
    (hord : z1.stop ≤ z2.start)
    (hfin : fin.first = 0 ∧ fin.stop = 9 ∧ fin.centers = [z1, z2])
    (hrc1 : 9 ≤ z1.start ∨ z1.stop ≤ 9) (hrc2 : 9 ≤ z2.start ∨ z2.stop ≤ 9)
    (hacc : ([z1, z2].filter fun z => decide (0 ≤ z.start ∧ z.stop ≤ 9)) = [z1, z2]) :
    Decomposition Nat where
  depth := 1
  rule := anyBlockRule
  steps := xs
  marks := [0, 9]
  ledger := {
    validMarks := by
      refine ⟨by decide, by decide, ?_⟩
      intro j hj
      have hlen : 9 ≤ xs.length := by have := fin.bounded.2; omega
      simp at hj; rcases hj with rfl | rfl <;> omega
    price := fun i => hullEndpoints xs[i.val]
    legal := by intro p hp; simp [anyBlockRule]
    completed := [fin]
    aligned := by simp [hfin.1, hfin.2.1]
    centers := [z1, z2]
    chronological := by simp [hord]
    actual := by intro w hw; simp at hw; rcases hw with rfl | rfl; exact h1; exact h2
    respectsCuts := by
      intro w hw j hj
      simp at hw hj
      rcases hw with rfl | rfl <;> rcases hj with rfl | rfl
      · left; exact Nat.zero_le _
      · exact hrc1
      · left; exact Nat.zero_le _
      · exact hrc2
    accounts := by
      intro b hb; simp at hb; subst hb
      rw [hfin.1, hfin.2.1, hfin.2.2]
      exact hacc
    origin := 9
    originBounded := by have := fin.bounded.2; omega
  }
  closingDir? := fun i => towerA4_Full.closingDir? 1 i
  closingAtBase := by intro h; cases h

def constTrueJudge : StrengthJudge Nat := fun _ _ _ _ => true

def dA4Curr : Decomposition Nat :=
  mkTwoCenterDecomp ysA4 z1A4Curr z2A4Curr finA4Curr
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨rfl, rfl, rfl⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

def dA4Net : Decomposition Nat :=
  mkTwoCenterDecomp ysA4Net z1A4Net z2A4Net finA4Net
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨rfl, rfl, rfl⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

def ysA4Q : List (Seg ℚ) := ysA4.map (Seg.mapEmb natToRatEmb)
def ysA4NetQ : List (Seg ℚ) := ysA4Net.map (Seg.mapEmb natToRatEmb)
def z1A4Q : Center ℚ := (Center.window? ysA4Q 0 3).get (by decide +kernel)
def z2A4Q : Center ℚ := (Center.window? ysA4Q 5 8).get (by decide +kernel)
def z1A4NQ : Center ℚ := (Center.window? ysA4NetQ 0 3).get (by decide +kernel)
def z2A4NQ : Center ℚ := (Center.window? ysA4NetQ 5 8).get (by decide +kernel)
def dA4QCurr : Decomposition ℚ := mkSingleCenterDecomp ysA4Q z1A4Q (by decide +kernel)
def dA4QNet : Decomposition ℚ := mkSingleCenterDecomp ysA4NetQ z1A4NQ (by decide +kernel)

set_option maxHeartbeats 12000000 in
theorem wit_A4_firstSell_secondSell_and_dynamics :
    StrictSegs zigA4_Full.val.items ∧
    ValidDecomp towerA4_Full = true ∧
    IsLocalCanonical towerA4_Full = true ∧
    isReversedBlock zigA4_Full.val.items 6 10 = true ∧
    isReversedBlock zigA4_Full.val.items 13 17 = true ∧
    isFirstSell dA4Curr constTrueJudge 9 = false ∧
    isFirstSell dA4Net constTrueJudge 9 = true ∧
    secondStrength? dA4Curr constTrueJudge .down 11 = none ∧
    secondStrength? dA4Net constTrueJudge .down 11 = some .intermediate ∧
    isSecondSell dA4Curr constTrueJudge 11 = false ∧
    isSecondSell dA4Net constTrueJudge 11 = true ∧
    DivGeometry.trendSide .up [z1A4Q, z2A4Q] = false ∧
    DivGeometry.trendSide .up [z1A4NQ, z2A4NQ] = true ∧
    (ForceWindow.ofDecomp? dA4QCurr 3 4 none).isNone = true ∧
    (ForceWindow.ofDecomp? dA4QNet 3 4 none).isSome = true ∧
    DivGeometry.leaveAt dA4QCurr z1A4Q .up 2 = true ∧
    DivGeometry.leaveAt dA4QNet z1A4NQ .up 2 = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-! ### 见证 A5：`TrendFormingProspect`（30 段默认九段真实规范塔） -/

def psA5_TFP : List Nat :=
  [3, 1, 8, 0, 6, 0, 10, 6, 8, 2, 3, 2, 5, 4, 6, 0, 1, 0, 8, 7, 10, 8, 10, 9,
   12, 9, 13, 11, 15, 14]

def zigA5_TFP : Zigzag Nat :=
  mkZigzagNat psA5_TFP (by decide +kernel) (by decide +kernel)

def c0A5_TFP : CutChain zigA5_TFP.val.items.length :=
  mkCutChain _ [0, 9, 12, 15, 18, 25, 28] (by decide) (by decide) (by decide)

def c1A5_TFP : CutChain zigA5_TFP.val.items.length :=
  mkCutChain _ [0, 18] (by decide) (by decide) (by decide)

def towerA5_TFP : LevelTower rCarryNine .firstSegment zigA5_TFP.val :=
  mkTower2 rCarryNine zigA5_TFP.val c0A5_TFP c1A5_TFP (by decide) rfl rfl (by decide +kernel)

def ysA5_TFP : List (Seg Nat) := (level1Of towerA5_TFP).getD []
def ysA5_TFPNet : List (Seg Nat) := relabelStageNet zigA5_TFP.val.items c0A5_TFP.marks ysA5_TFP
def zA5Curr : Center Nat := (Center.window? ysA5_TFP 0 4).get (by decide +kernel)
def zA5Net : Center Nat := (Center.window? ysA5_TFPNet 0 4).get (by decide +kernel)

set_option maxHeartbeats 12000000 in
theorem wit_A5_trendFormingProspect :
    StrictSegs zigA5_TFP.val.items ∧
    ValidDecomp towerA5_TFP = true ∧
    IsLocalCanonical towerA5_TFP = true ∧
    isReversedBlock zigA5_TFP.val.items 18 25 = true ∧
    TrendFormingProspect ysA5_TFP [zA5Curr] .up 6 = true ∧
    TrendFormingProspect ysA5_TFPNet [zA5Net] .up 6 = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### 见证 A6：`trendEndClassify`（33 段默认九段真实规范塔 + 真实价格历史） -/

def psA6FullNat : List Nat :=
  [0, 16, 4, 24, 20, 22, 12, 16, 14, 48, 6, 8, 2, 10, 9, 34, 30, 38,
   35, 40, 30, 34, 31, 44, 38, 40, 30,
   34, 31, 33, 25, 27, 26, 29, 28]

def hA6Pre : List ℚ :=
  [0, 16, 4, 24, 20, 22, 12, 16, 14, 48, 6, 8, 2, 10, 9, 34, 30, 38,
   35, 40, 30, 34, 31, 44, 38, 40, 30].map (fun n : Nat => (n : ℚ))

def hA6Tail : List ℚ :=
  [34, 31, 33, 25, 27, 26, 29, 28].map (fun n : Nat => (n : ℚ))

def zigA6Full : Zigzag Nat :=
  mkZigzagNat psA6FullNat (by decide +kernel) (by decide +kernel)

def c0A6Full : CutChain zigA6Full.val.items.length :=
  mkCutChain _ [0, 3, 6, 10, 13, 17, 20, 23, 26, 30, 33] (by decide) (by decide) (by decide)

def c1A6Full : CutChain zigA6Full.val.items.length :=
  mkCutChain _ [0, 10, 30] (by decide) (by decide) (by decide)

def towerA6Full : LevelTower rCarryNine .firstSegment zigA6Full.val :=
  mkTower2 rCarryNine zigA6Full.val c0A6Full c1A6Full (by decide) rfl rfl (by decide +kernel)

def ysA6CurrQ : List (Seg ℚ) :=
  ((level1Of towerA6Full).getD []).map (Seg.mapEmb natToRatEmb)

def ysA6NetFullQ : List (Seg ℚ) :=
  (relabelStageNet zigA6Full.val.items c0A6Full.marks ((level1Of towerA6Full).getD [])).map
    (Seg.mapEmb natToRatEmb)

def ysA6NetPreQ : List (Seg ℚ) := ysA6NetFullQ.take 8

/-- 在现行 `.firstSegment` 方向标签下，对任意规则 `rule`，都不存在将 `towerA6Full` 第 1 层段列
    绑定到真实价格历史 `hA6Pre ++ hA6Tail` 的 `DivFrame`（第 2 段 `[6, 10)` 标 `.up` 而实由 12 降至 6）。 -/
theorem wit_A6_no_real_divFrame_curr (rule : BlockRule.{0})
    (f : DivFrame rule 1 (hA6Pre ++ hA6Tail))
    (hsteps : f.stage.steps = ysA6CurrQ) : False := by
  have hlen : 2 < f.stage.steps.length := by rw [hsteps]; decide +kernel
  have hobs := f.observed ⟨2, hlen⟩
  have heq2 : f.stage.steps[2] = ysA6CurrQ[2]'(by decide +kernel) := by simp [hsteps]
  have hdir2 : (f.stage.steps[2]).dir = .up := by rw [heq2]; decide +kernel
  have hsrc2 : (f.stage.steps[2]).source = ⟨6, 10, by decide⟩ := by rw [heq2]; decide +kernel
  have hent_eq : (hA6Pre ++ hA6Tail)[6]? = some 12 := by decide +kernel
  have hext_eq : (hA6Pre ++ hA6Tail)[10]? = some 6 := by decide +kernel
  have hp_ent : (f.stage.ledger.price ⟨2, hlen⟩).entry = 12 := by
    have h1 := hobs.2.2.1
    rw [hsrc2] at h1
    rw [hent_eq] at h1
    exact Option.some.inj h1.symm
  have hp_ext : (f.stage.ledger.price ⟨2, hlen⟩).exit = 6 := by
    have h2 := hobs.2.2.2
    rw [hsrc2] at h2
    rw [hext_eq] at h2
    exact Option.some.inj h2.symm
  have hdir := (f.stage.ledger.price ⟨2, hlen⟩).directed
  rw [hdir2, hp_ent, hp_ext] at hdir
  exact absurd hdir (by decide)

private def checkRealEp (h : List ℚ) (s : Seg ℚ) : Bool :=
  match h[s.source.first]?, h[s.source.last]? with
  | some e, some x =>
    decide (s.range.lo ≤ e ∧ e ≤ s.range.hi ∧ s.range.lo ≤ x ∧ x ≤ s.range.hi) &&
    match s.dir with | .up => decide (e ≤ x) | .down => decide (x ≤ e)
  | _, _ => false

private theorem checkRealEp_some {h : List ℚ} {s : Seg ℚ} (hc : checkRealEp h s = true) :
    h[s.source.first]?.isSome = true ∧ h[s.source.last]?.isSome = true := by
  unfold checkRealEp at hc
  cases he : h[s.source.first]? <;> cases hx : h[s.source.last]? <;> simp [he, hx] at hc ⊢

private def mkRealEpFromCheck (h : List ℚ) (s : Seg ℚ) (hc : checkRealEp h s = true) :
    DirectedEndpoints s :=
  let hp := checkRealEp_some hc
  let e := (h[s.source.first]?).get hp.1
  let x := (h[s.source.last]?).get hp.2
  have h1 : h[s.source.first]? = some e := (Option.some_get hp.1).symm
  have h2 : h[s.source.last]? = some x := (Option.some_get hp.2).symm
  have hcond :
      (s.range.lo ≤ e ∧ e ≤ s.range.hi ∧ s.range.lo ≤ x ∧ x ≤ s.range.hi) ∧
      (match s.dir with | .up => e ≤ x | .down => x ≤ e) := by
    unfold checkRealEp at hc
    rw [h1, h2] at hc
    have hpair := Bool.and_eq_true_iff.mp hc
    refine ⟨of_decide_eq_true hpair.1, ?_⟩
    cases hd : s.dir <;> rw [hd] at hpair <;> exact of_decide_eq_true hpair.2
  ⟨e, x, ⟨hcond.1.1, hcond.1.2.1⟩, ⟨hcond.1.2.2.1, hcond.1.2.2.2⟩, hcond.2⟩

private theorem mkRealEp_obs (h : List ℚ) (s : Seg ℚ) (hc : checkRealEp h s = true) :
    h[s.source.first]? = some (mkRealEpFromCheck h s hc).entry ∧
    h[s.source.last]? = some (mkRealEpFromCheck h s hc).exit :=
  ⟨(Option.some_get (checkRealEp_some hc).1).symm, (Option.some_get (checkRealEp_some hc).2).symm⟩

def frameA6PreNet : DivFrame anyBlockRule 1 hA6Pre :=
  let z1 := (Center.window? ysA6NetPreQ 0 3).get (by decide +kernel)
  let z2 := (Center.window? ysA6NetPreQ 5 8).get (by decide +kernel)
  have hall : ∀ i : Fin ysA6NetPreQ.length, checkRealEp hA6Pre ysA6NetPreQ[i.val] = true := by
    decide +kernel
  {
    stage := {
      depth := 1
      rule := anyBlockRule
      steps := ysA6NetPreQ
      marks := [0]
      ledger := {
        validMarks := by decide +kernel
        price := fun i => mkRealEpFromCheck hA6Pre ysA6NetPreQ[i.val] (hall i)
        legal := by intro p hp; simp at hp
        completed := []
        aligned := rfl
        centers := [z1, z2]
        chronological := by decide +kernel
        actual := by
          intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩
        respectsCuts := by
          intro w hw j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj
          left; exact Nat.zero_le _
        accounts := by intro b hb; simp at hb
        origin := 0
        originBounded := Nat.zero_le _
      }
      closingDir? := fun i => ysA6NetPreQ[i]?.map Seg.dir
      closingAtBase := by intro h; cases h
    }
    atRule := rfl
    atDepth := rfl
    observed := by
      intro i
      have hobs := mkRealEp_obs hA6Pre ysA6NetPreQ[i.val] (hall i)
      have h1 : ∀ k : Fin ysA6NetPreQ.length,
          ysA6NetPreQ[k.val].source.last < hA6Pre.length ∧
          DivGeometry.bounds? hA6Pre ysA6NetPreQ[k.val].source =
            some (ysA6NetPreQ[k.val].range.lo, ysA6NetPreQ[k.val].range.hi) := by
        decide +kernel
      exact ⟨(h1 i).1, (h1 i).2, hobs.1, hobs.2⟩
    chronological := by change List.Pairwise (fun a b => a.source.last ≤ b.source.first) ysA6NetPreQ; decide +kernel
    opened := none
    boundary := by intro j hj; cases hj
  }

def frameA6FullNet : DivFrame anyBlockRule 1 (hA6Pre ++ hA6Tail) :=
  let z1 := (Center.window? ysA6NetFullQ 0 3).get (by decide +kernel)
  let z2 := (Center.window? ysA6NetFullQ 5 9).get (by decide +kernel)
  let fin : Finished ysA6NetFullQ :=
    ⟨0, 10, by decide +kernel, [z1, z2], by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hall : ∀ i : Fin ysA6NetFullQ.length,
      checkRealEp (hA6Pre ++ hA6Tail) ysA6NetFullQ[i.val] = true := by
    decide +kernel
  {
    stage := {
      depth := 1
      rule := anyBlockRule
      steps := ysA6NetFullQ
      marks := [0, 10]
      ledger := {
        validMarks := by decide +kernel
        price := fun i => mkRealEpFromCheck (hA6Pre ++ hA6Tail) ysA6NetFullQ[i.val] (hall i)
        legal := by intro p hp; simp [anyBlockRule]
        completed := [fin]
        aligned := rfl
        centers := [z1, z2]
        chronological := by decide +kernel
        actual := by
          intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩
        respectsCuts := by
          intro w hw j hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hj
          rcases hw with rfl | rfl <;> rcases hj with rfl | rfl <;> decide +kernel
        accounts := by
          intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
          decide +kernel
        origin := 0
        originBounded := Nat.zero_le _
      }
      closingDir? := fun i => ysA6NetFullQ[i]?.map Seg.dir
      closingAtBase := by intro h; cases h
    }
    atRule := rfl
    atDepth := rfl
    observed := by
      intro i
      have hobs := mkRealEp_obs (hA6Pre ++ hA6Tail) ysA6NetFullQ[i.val] (hall i)
      have h1 : ∀ k : Fin ysA6NetFullQ.length,
          ysA6NetFullQ[k.val].source.last < (hA6Pre ++ hA6Tail).length ∧
          DivGeometry.bounds? (hA6Pre ++ hA6Tail) ysA6NetFullQ[k.val].source =
            some (ysA6NetFullQ[k.val].range.lo, ysA6NetFullQ[k.val].range.hi) := by
        decide +kernel
      exact ⟨(h1 i).1, (h1 i).2, hobs.1, hobs.2⟩
    chronological := by change List.Pairwise (fun a b => a.source.last ≤ b.source.first) ysA6NetFullQ; decide +kernel
    opened := none
    boundary := by intro j hj; cases hj
  }

def analyseA6Net : DivAnalysis anyBlockRule := fun k h =>
  if hk : k = 1 then
    if h1 : h = hA6Pre then some (hk ▸ h1 ▸ frameA6PreNet)
    else if h2 : h = hA6Pre ++ hA6Tail then some (hk ▸ h2 ▸ frameA6FullNet)
    else none
  else none

def dummySpecA6 : ForceSpec :=
  ⟨⟨⟨10, 17, by decide⟩, ⟨26, 29, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

set_option maxHeartbeats 12000000 in
/-- 真实规范塔 `towerA6Full`（33 段默认九段）上的 `trendEndClassify` 见证：
    1. 净方向下可构造绑定真实价格历史的前缀与延拓 `DivFrame`，且 `trendEndClassify ... .reverseThird = true`；
    2. 现行 `.firstSegment` 下，任何将第 1 层段列绑定为 `towerA6Full` 现行段列的分析器（无论何规则）
       在延拓历史均无法构造 `DivFrame`，从而 `trendEndClassify ... .reverseThird = false`。 -/
theorem wit_A6_trendEndClassify_net_true_curr_impossible :
    StrictSegs zigA6Full.val.items ∧
    ValidDecomp towerA6Full = true ∧
    IsLocalCanonical towerA6Full = true ∧
    trendEndClassify anyBlockRule analyseA6Net 1 0 hA6Pre hA6Tail .up dummySpecA6 .strict .reverseThird = true ∧
    (∀ (rule : BlockRule.{0}) (an : DivAnalysis rule),
      (∀ f, an 1 (hA6Pre ++ hA6Tail) = some f → f.stage.steps = ysA6CurrQ) →
      trendEndClassify rule an 1 0 hA6Pre hA6Tail .up dummySpecA6 .strict .reverseThird = false) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro rule an han
  have hnone : an 1 (hA6Pre ++ hA6Tail) = none := by
    cases h : an 1 (hA6Pre ++ hA6Tail) with
    | none => rfl
    | some f => exact False.elim (wit_A6_no_real_divFrame_curr rule f (han f h))
  unfold trendEndClassify DivGeometry.confirmedCase?
  cases an 1 hA6Pre <;> simp [hnone]

/-! ### 见证 A7：`DivGeometry.consolWindowPair` 与 `DivGeometry.consolWindows`（`towerA4_Full` 前缀） -/

def hA4Consol : List ℚ :=
  (psA4_Full.take 30).map (fun n : Nat => (n : ℚ))

def ysA4ConsolCurrQ : List (Seg ℚ) := ysA4Q.take 8
def ysA4ConsolNetQ : List (Seg ℚ) := ysA4NetQ.take 8

/-- 在现行 `.firstSegment` 下，因第 4 段 `[13, 17)` 为逆向块（首段向下标 `.down` 而实由 10 升至 38），
    对任意规则均无法构造绑定 `ysA4ConsolCurrQ` 到真实历史 `hA4Consol` 的 `DivFrame`。 -/
theorem wit_A7_no_real_divFrame_curr (rule : BlockRule.{0})
    (f : DivFrame rule 1 hA4Consol)
    (hsteps : f.stage.steps = ysA4ConsolCurrQ) : False := by
  have hlen : 4 < f.stage.steps.length := by rw [hsteps]; decide +kernel
  have hobs := f.observed ⟨4, hlen⟩
  have heq4 : f.stage.steps[4] = ysA4ConsolCurrQ[4]'(by decide +kernel) := by simp [hsteps]
  have hdir4 : (f.stage.steps[4]).dir = .down := by rw [heq4]; decide +kernel
  have hsrc4 : (f.stage.steps[4]).source = ⟨13, 17, by decide⟩ := by rw [heq4]; decide +kernel
  have hent_eq : hA4Consol[13]? = some 10 := by decide +kernel
  have hext_eq : hA4Consol[17]? = some 38 := by decide +kernel
  have hp_ent : (f.stage.ledger.price ⟨4, hlen⟩).entry = 10 := by
    have h1 := hobs.2.2.1
    rw [hsrc4] at h1; rw [hent_eq] at h1
    exact Option.some.inj h1.symm
  have hp_ext : (f.stage.ledger.price ⟨4, hlen⟩).exit = 38 := by
    have h2 := hobs.2.2.2
    rw [hsrc4] at h2; rw [hext_eq] at h2
    exact Option.some.inj h2.symm
  have hdir := (f.stage.ledger.price ⟨4, hlen⟩).directed
  rw [hdir4, hp_ent, hp_ext] at hdir
  exact absurd hdir (by decide)

def frameA4ConsolNet : DivFrame anyBlockRule 1 hA4Consol :=
  let z1 := (Center.window? ysA4ConsolNetQ 0 3).get (by decide +kernel)
  let z2 := (Center.window? ysA4ConsolNetQ 5 8).get (by decide +kernel)
  have hall : ∀ i : Fin ysA4ConsolNetQ.length,
      checkRealEp hA4Consol ysA4ConsolNetQ[i.val] = true := by
    decide +kernel
  {
    stage := {
      depth := 1
      rule := anyBlockRule
      steps := ysA4ConsolNetQ
      marks := [0]
      ledger := {
        validMarks := by decide +kernel
        price := fun i => mkRealEpFromCheck hA4Consol ysA4ConsolNetQ[i.val] (hall i)
        legal := by intro p hp; simp at hp
        completed := []
        aligned := rfl
        centers := [z1, z2]
        chronological := by decide +kernel
        actual := by
          intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩
        respectsCuts := by
          intro w hw j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj
          left; exact Nat.zero_le _
        accounts := by intro b hb; simp at hb
        origin := 0
        originBounded := Nat.zero_le _
      }
      closingDir? := fun i => ysA4ConsolNetQ[i]?.map Seg.dir
      closingAtBase := by intro h; cases h
    }
    atRule := rfl
    atDepth := rfl
    observed := by
      intro i
      have hobs := mkRealEp_obs hA4Consol ysA4ConsolNetQ[i.val] (hall i)
      have h1 : ∀ k : Fin ysA4ConsolNetQ.length,
          ysA4ConsolNetQ[k.val].source.last < hA4Consol.length ∧
          DivGeometry.bounds? hA4Consol ysA4ConsolNetQ[k.val].source =
            some (ysA4ConsolNetQ[k.val].range.lo, ysA4ConsolNetQ[k.val].range.hi) := by
        decide +kernel
      exact ⟨(h1 i).1, (h1 i).2, hobs.1, hobs.2⟩
    chronological := by
      change List.Pairwise (fun a b => a.source.last ≤ b.source.first) ysA4ConsolNetQ
      decide +kernel
    opened := some 26
    boundary := by
      intro j hj
      injection hj with hj'
      subst hj'
      change 26 < hA4Consol.length ∧
        match ysA4ConsolNetQ.getLast? with
        | none => 26 = 0
        | some s => s.source.last = 26 ∨ s.source.last + 1 = 26
      have hlast : ysA4ConsolNetQ.getLast? = some (ysA4ConsolNetQ[7]'(by decide +kernel)) := by
        decide +kernel
      rw [hlast]
      exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
  }

set_option maxHeartbeats 12000000 in
/-- 在真实规范塔 `towerA4_Full` 上，`DivGeometry.consolWindowPair` 与 `consolWindows`
    在净方向下同时构造出入枢盘整背驰窗（第 4 段 `[13, 17)` 为 `.up` 入枢段）与再离盘整背驰窗，
    而在现行 `.firstSegment` 下因第 4 段逆向导致 `DivFrame` 不存在从而 `ConsolDiv`、`ConsolDivEntry`、`ConsolDivRepeat` 恒为 `false`。 -/
theorem wit_A7_consolWindowPair_and_consolDiv :
    (DivGeometry.consolWindowPair frameA4ConsolNet 4 .up).1.isSome = true ∧
    (DivGeometry.consolWindowPair frameA4ConsolNet 4 .up).2.isSome = true ∧
    (DivGeometry.consolWindows frameA4ConsolNet 4 .up).length = 2 ∧
    (∀ (rule : BlockRule.{0}) (an : DivAnalysis rule) (spec : ForceSpec) (mode : ForceCompareMode),
      (∀ f, an 1 hA4Consol = some f → f.stage.steps = ysA4ConsolCurrQ) →
      ConsolDiv rule an 1 4 hA4Consol .up spec mode = false ∧
      ConsolDivEntry rule an 1 4 hA4Consol .up spec mode = false ∧
      ConsolDivRepeat rule an 1 4 hA4Consol .up spec mode = false) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro rule an spec mode han
  have hnone : an 1 hA4Consol = none := by
    cases h : an 1 hA4Consol with
    | none => rfl
    | some f => exact False.elim (wit_A7_no_real_divFrame_curr rule f (han f h))
  simp [ConsolDiv, ConsolDivEntry, ConsolDivRepeat, hnone]

end ConsumerWitnesses

end ChanExplore.Measure2493.PartA
