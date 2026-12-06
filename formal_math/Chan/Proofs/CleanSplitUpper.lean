module

public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CleanSplitRelations

/-!
# 洁净九段三分的上一层成核、底层自动性与第 1 层长度下界（#2515）

本模块针对主干 `Chan.Defs.Level.cleanSplitRule` 与现行默认档
`Chan.Defs.Level.carryNineRule Chan.Defs.Level.CarryNineParams.default`，
在任意宇宙层 `u` 与任意线性序价格载体 `P : Type u` 上建立：
1. 上一层成核定理：`Chan.Proofs.CleanSplit.cleanNine_coarsen_upper_seeds`（任意一般段列、
   允许前导段 `i ≤ s`、任意粗化方向策略）与 `Chan.Proofs.CleanSplit.cleanNine_ascend_upper_seeds`
   （落在实际 `Chan.Defs.Level.Stage.ascend` 所得上层段列 `up.items` 的位置 `m`）。
   上一层成核不等于上一层已经产生切点行；
2. 底层 `Chan.Defs.Alt.Zigzag` 自动性定理：`Chan.Proofs.CleanSplit.zigzag_window9_imp_nineAt` 与
   `Chan.Proofs.CleanSplit.zigzag_window9_imp_mid_seed`。两条定理均限定在相邻段方向交替且共端的
   `Chan.Defs.Alt.Zigzag P` 上，不适用于一般的非共端段列；
3. 第 1 层切点行长度下界：`Chan.Proofs.CleanSplit.zigzag_len_le_12_no_l1_cuts`
   （对长度不超过 12 的任意 `Chan.Defs.Alt.Zigzag P` 与任意粗化方向策略，两条规则的规范塔均满足
   `cuts[1]? = none`）。
-/

@[expose] public section

namespace Chan.Proofs.CleanSplit

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section UpperSeedingAndZigzag

variable {P : Type u} [LinearOrder P]

private theorem hullInterval_contains_init (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).contains a := by
  induction bs generalizing a with
  | nil => exact ⟨le_refl _, le_refl _⟩
  | cons b tail ih =>
    simp only [hullInterval, List.foldl_cons]
    have h1 := ih ⟨min a.lo b.lo, max a.hi b.hi,
      le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    exact ⟨le_trans h1.1 (min_le_left _ _), le_trans (le_max_left _ _) h1.2⟩

private theorem hullInterval_contains_mem (a : Bar P) (bs : List (Bar P)) {b : Bar P}
    (hb : b ∈ bs) : (hullInterval a bs).contains b := by
  induction bs generalizing a with
  | nil => simp at hb
  | cons x tail ih =>
    simp only [hullInterval, List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | htail
    · have h1 := hullInterval_contains_init
        ⟨min a.lo b.lo, max a.hi b.hi,
          le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩ tail
      exact ⟨le_trans h1.1 (min_le_right _ _), le_trans (le_max_right _ _) h1.2⟩
    · exact ih _ htail

private theorem hullInterval_hi_le_of_all {a : Bar P} {bs : List (Bar P)} {p : P}
    (ha : a.hi ≤ p) (hbs : ∀ b ∈ bs, b.hi ≤ p) : (hullInterval a bs).hi ≤ p := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b tail ih =>
    simp only [hullInterval, List.foldl_cons]
    apply ih (max_le ha (hbs b (List.mem_cons_self ..)))
    intro x hx; exact hbs x (List.mem_cons_of_mem _ hx)

private theorem hullInterval_ge_lo_of_all {a : Bar P} {bs : List (Bar P)} {p : P}
    (ha : p ≤ a.lo) (hbs : ∀ b ∈ bs, p ≤ b.lo) : p ≤ (hullInterval a bs).lo := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b tail ih =>
    simp only [hullInterval, List.foldl_cons]
    apply ih (le_min ha (hbs b (List.mem_cons_self ..)))
    intro x hx; exact hbs x (List.mem_cons_of_mem _ hx)

private theorem coarsen_contains_mem {xs : List (Seg P)} {i j : Nat} {dir : CoarseDirPolicy} {g : Seg P}
    (hc : BlockRule.coarsen xs i j dir = some g) {k : Nat} (hk1 : i ≤ k) (hk2 : k < j)
    (hklen : k < xs.length) :
    g.range.contains (xs[k]'hklen).range := by
  unfold BlockRule.coarsen at hc
  split at hc
  · rename_i hbd
    cases hex : xs.extract i j with
    | nil => simp [hex] at hc
    | cons a tail =>
      simp only [hex, Option.some.injEq] at hc
      subst hc
      have hmem : xs[k]'hklen ∈ a :: tail := by
        rw [← hex]
        have hlen : (xs.extract i j).length = j - i := by simp [List.extract]; omega
        have hidx : k - i < (xs.extract i j).length := by omega
        have hget : (xs.extract i j)[k - i]'hidx = xs[k]'hklen := by
          simp only [List.extract, List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [← hget]; exact List.getElem_mem hidx
      rcases List.mem_cons.mp hmem with h_eq | htl
      · rw [h_eq]; exact hullInterval_contains_init a.range (tail.map Seg.range)
      · exact hullInterval_contains_mem a.range (tail.map Seg.range) (List.mem_map_of_mem htl)
  · contradiction

private theorem coarsen_contains_sub {xs : List (Seg P)} {i s j : Nat} {dir1 dir2 : CoarseDirPolicy}
    {gBig gSmall : Seg P}
    (hBig : BlockRule.coarsen xs i j dir1 = some gBig)
    (hSmall : BlockRule.coarsen xs s j dir2 = some gSmall)
    (his : i ≤ s) :
    gBig.range.contains gSmall.range := by
  unfold BlockRule.coarsen at hSmall
  split at hSmall
  · rename_i hbd
    cases hex : xs.extract s j with
    | nil => simp [hex] at hSmall
    | cons a tail =>
      simp only [hex, Option.some.injEq] at hSmall
      subst hSmall
      have hmem_in : ∀ seg ∈ a :: tail, gBig.range.contains seg.range := by
        intro seg hseg
        rw [← hex] at hseg
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hseg
        have hlen : (xs.extract s j).length = j - s := by simp [List.extract]; omega
        have hsm : s + m < xs.length := by omega
        have hget : (xs.extract s j)[m]'hm = xs[s + m]'hsm := by
          simp only [List.extract, List.getElem_take, List.getElem_drop]
        rw [hget]
        exact coarsen_contains_mem hBig (by omega) (by omega) hsm
      have ha_c := hmem_in a (List.mem_cons_self ..)
      have htl_c : ∀ b ∈ tail.map Seg.range, gBig.range.contains b := by
        intro b hb
        obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp hb
        exact hmem_in seg (List.mem_cons_of_mem _ hseg)
      exact ⟨hullInterval_ge_lo_of_all ha_c.1 (fun b hb => (htl_c b hb).1),
             hullInterval_hi_le_of_all ha_c.2 (fun b hb => (htl_c b hb).2)⟩
  · contradiction

private theorem coarsen_range_indep_dir (xs : List (Seg P)) (i j : Nat) (d1 d2 : CoarseDirPolicy)
    {g1 g2 : Seg P} (h1 : BlockRule.coarsen xs i j d1 = some g1)
    (h2 : BlockRule.coarsen xs i j d2 = some g2) : g1.range = g2.range := by
  unfold BlockRule.coarsen at h1 h2
  split at h1
  · rename_i hbd
    simp [hbd] at h2
    cases hex : xs.extract i j with
    | nil => simp [hex] at h1
    | cons a tail =>
      simp only [hex, Option.some.injEq] at h1 h2
      rw [← h1, ← h2]
  · contradiction

private theorem window?_len3_isSome {xs : List (Seg P)} {m : Nat} {g1 g2 g3 : Seg P}
    (hmlen : m + 3 ≤ xs.length)
    (hex : xs.extract m (m + 3) = [g1, g2, g3])
    (hseed : (seedBounds g1 g2 g3).1 ≤ (seedBounds g1 g2 g3).2) :
    (Center.window? xs m (m + 3)).isSome = true := by
  unfold Center.window?
  simp only [show ¬ (m + 3 > xs.length) by omega, ↓reduceIte, hex]
  rw [dite_eq_left hseed]
  have hempty : ∀ seg ∈ ([] : List (Seg P)),
      overlaps (⟨(seedBounds g1 g2 g3).1, (seedBounds g1 g2 g3).2, hseed⟩ : Bar P) seg.range := by simp
  rw [dite_eq_left hempty]; rfl

/-- 上一层成核定理（粗化三块版）：在任意一般段列 `xs` 上，若 `i ≤ s` 且 `cleanNineAt xs s = true`，
则对任意粗化方向策略 `dir`，将 `[i, s + 3)`、`[s + 3, s + 6)`、`[s + 6, s + 9)` 粗化所得三段
`[g1, g2, g3]` 存在且满足 `Center.CanSeedCenter [g1, g2, g3] 0 = true` 与
`(Center.window? [g1, g2, g3] 0 3).isSome = true`。
上一层成核不等于上一层已经结块。 -/
theorem cleanNine_coarsen_upper_seeds (xs : List (Seg P)) {i s : Nat} (his : i ≤ s)
    (hclean : cleanNineAt xs s = true) (dir : CoarseDirPolicy) :
    ∃ g1 g2 g3 : Seg P,
      BlockRule.coarsen xs i (s + 3) dir = some g1 ∧
      BlockRule.coarsen xs (s + 3) (s + 6) dir = some g2 ∧
      BlockRule.coarsen xs (s + 6) (s + 9) dir = some g3 ∧
      Center.CanSeedCenter [g1, g2, g3] 0 = true ∧
      (Center.window? [g1, g2, g3] 0 3).isSome = true := by
  have hna := cleanNineAt_imp_nineAt hclean
  unfold nineAt at hna
  obtain ⟨hw9, hov_m⟩ := Bool.and_eq_true_iff.mp hna
  obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
  have h9le : s + 9 ≤ xs.length := (window?_le_len hz9).2
  obtain ⟨a, ha⟩ := coarsen_exists xs .firstSegment (show s < s + 3 by omega) (by omega)
  obtain ⟨b, hb⟩ := coarsen_exists xs .firstSegment (show s + 3 < s + 6 by omega) (by omega)
  obtain ⟨c, hc⟩ := coarsen_exists xs .firstSegment (show s + 6 < s + 9 by omega) h9le
  simp only [ha, hb, hc, decide_eq_true_eq] at hov_m
  obtain ⟨g1, hg1⟩ := coarsen_exists xs dir (show i < s + 3 by omega) (by omega)
  obtain ⟨g2, hg2⟩ := coarsen_exists xs dir (show s + 3 < s + 6 by omega) (by omega)
  obtain ⟨g3, hg3⟩ := coarsen_exists xs dir (show s + 6 < s + 9 by omega) h9le
  have hg1_sup : g1.range.contains a.range := coarsen_contains_sub hg1 ha his
  have hg2_eq : g2.range = b.range := coarsen_range_indep_dir xs (s + 3) (s + 6) dir .firstSegment hg2 hb
  have hg3_eq : g3.range = c.range := coarsen_range_indep_dir xs (s + 6) (s + 9) dir .firstSegment hg3 hc
  have hseed : (seedBounds g1 g2 g3).1 ≤ (seedBounds g1 g2 g3).2 := by
    simp only [overlapsList, List.foldl_cons, List.foldl_nil] at hov_m
    simp only [seedBounds, hg2_eq, hg3_eq]
    have hlo : max (max g1.range.lo b.range.lo) c.range.lo ≤ max (max a.range.lo b.range.lo) c.range.lo :=
      max_le_max_right c.range.lo (max_le_max_right b.range.lo hg1_sup.1)
    have hhi : min (min a.range.hi b.range.hi) c.range.hi ≤ min (min g1.range.hi b.range.hi) c.range.hi :=
      min_le_min_right c.range.hi (min_le_min_right b.range.hi hg1_sup.2)
    exact le_trans hlo (le_trans hov_m hhi)
  refine ⟨g1, g2, g3, hg1, hg2, hg3, ?_, ?_⟩
  · unfold Center.CanSeedCenter; simp [hseed]
  · exact window?_len3_isSome (by simp) rfl hseed

/-- 上一层成核定理（升层版）：若 `st.ascend dir row = some (lc, up)`，
局部切点行在连续四项 `m, m + 1, m + 2, m + 3` 处依次取 `i, s + 3, s + 6, s + 9`（`i ≤ s`），
且 `cleanNineAt st.items s = true`，则升层所得上层段列 `up.items` 在下标 `m` 处成核
（`Center.CanSeedCenter up.items m = true` 且 `(Center.window? up.items m (m + 3)).isSome = true`）。
上一层成核不等于上一层已经结块。 -/
theorem cleanNine_ascend_upper_seeds (st : Stage P) (dir : CoarseDirPolicy)
    {row lc : List Nat} {up : Stage P} {m i s : Nat}
    (hasc : st.ascend dir row = some (lc, up))
    (hm3 : m + 3 < lc.length)
    (hi : lc[m]'(by omega) = i)
    (h1 : lc[m + 1]'(by omega) = s + 3)
    (h2 : lc[m + 2]'(by omega) = s + 6)
    (h3 : lc[m + 3]'hm3 = s + 9)
    (his : i ≤ s)
    (hclean : cleanNineAt st.items s = true) :
    Center.CanSeedCenter up.items m = true ∧
    (Center.window? up.items m (m + 3)).isSome = true := by
  obtain ⟨g1, g2, g3, hg1, hg2, hg3, hcs, _⟩ :=
    cleanNine_coarsen_upper_seeds st.items his hclean dir
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · cases hmap : ((row.map (fun j => st.raw.idxOf j)).zip (row.map (fun j => st.raw.idxOf j)).tail).mapM
      (fun p => BlockRule.coarsen st.items p.1 p.2 dir) with
    | none => simp [hmap] at hasc
    | some bs =>
      simp only [Option.bind_eq_bind, hmap, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨hlc_eq, hup_eq⟩ := hasc
      rw [hlc_eq] at hmap
      subst hup_eq
      have hmap_get : ∀ {α β : Type _} {f : α → Option β} {xs : List α} {ys : List β},
          xs.mapM f = some ys →
          ∃ hlen : ys.length = xs.length, ∀ idx (hidx : idx < xs.length),
            f (xs[idx]'hidx) = some (ys[idx]'(hlen ▸ hidx)) := by
        intro α β f xs
        induction xs with
        | nil =>
          intro ys h; simp [List.mapM_nil] at h; subst h; exact ⟨rfl, fun _ h => by simp at h⟩
        | cons x xs ih =>
          intro ys h
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨y, hy, ys', hys', rfl⟩ := h
          obtain ⟨hl, hall⟩ := ih hys'
          refine ⟨by simp [hl], fun idx hidx => ?_⟩
          cases idx with
          | zero => simpa using hy
          | succ n => simpa using hall n (by simp at hidx; omega)
      obtain ⟨hbs_len, hbs_get⟩ := hmap_get hmap
      have hzlen : (lc.zip lc.tail).length = lc.length - 1 := by
        simp [List.length_zip, List.length_tail]
      have hm_lt : m < (lc.zip lc.tail).length := by omega
      have hm1_lt : m + 1 < (lc.zip lc.tail).length := by omega
      have hm2_lt : m + 2 < (lc.zip lc.tail).length := by omega
      have hb0 : bs[m]'(by omega) = g1 := by
        have h := hbs_get m hm_lt
        simp only [List.getElem_zip, List.getElem_tail, hi, h1] at h
        rw [hg1] at h; exact (Option.some.inj h).symm
      have hb1 : bs[m + 1]'(by omega) = g2 := by
        have h := hbs_get (m + 1) hm1_lt
        simp only [List.getElem_zip, List.getElem_tail, h1, h2] at h
        rw [hg2] at h; exact (Option.some.inj h).symm
      have hb2 : bs[m + 2]'(by omega) = g3 := by
        have h := hbs_get (m + 2) hm2_lt
        simp only [List.getElem_zip, List.getElem_tail, h2, h3] at h
        rw [hg3] at h; exact (Option.some.inj h).symm
      have hcs_up : Center.CanSeedCenter bs m = true := by
        unfold Center.CanSeedCenter at hcs ⊢
        rw [List.getElem?_eq_getElem (show m < bs.length by omega),
            List.getElem?_eq_getElem (show m + 1 < bs.length by omega),
            List.getElem?_eq_getElem (show m + 2 < bs.length by omega),
            hb0, hb1, hb2]
        simpa using hcs
      have hex_up : bs.extract m (m + 3) = [g1, g2, g3] := by
        apply List.ext_getElem
        · simp [List.extract]; omega
        · intro idx _ hi2
          simp only [List.extract, List.getElem_take, List.getElem_drop]
          rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by simp at hi2; omega) with rfl | rfl | rfl
          · simpa using hb0
          · simpa using hb1
          · simpa using hb2
      have hw3_up : (Center.window? bs m (m + 3)).isSome = true := by
        have hseed : (seedBounds g1 g2 g3).1 ≤ (seedBounds g1 g2 g3).2 := by
          unfold Center.CanSeedCenter at hcs; simpa using hcs
        exact window?_len3_isSome (by omega) hex_up hseed
      exact ⟨hcs_up, hw3_up⟩

private theorem zigzag_adj_eq (z : Zigzag P) {k : Nat} (hk : k + 1 < z.val.items.length) :
    (z.val.items[k]'(by omega)).zigEnd = (z.val.items[k + 1]'hk).zigStart := by
  have hk' : k < (z.val.items.zip z.val.items.tail).length := by
    simp [List.length_zip, List.length_tail]; omega
  have hmem := List.getElem_mem hk'
  have hget : (z.val.items.zip z.val.items.tail)[k]'hk' =
      (z.val.items[k]'(by omega), z.val.items[k + 1]'hk) := by
    simp [List.getElem_zip, List.getElem_tail]
  rw [hget] at hmem
  exact z.property _ hmem

private theorem zigEnd_mem_range (s : Seg P) : s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by
  cases h : s.dir <;> simp [Seg.zigEnd, h, s.range.ordered]

private theorem zigStart_mem_range (s : Seg P) : s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by
  cases h : s.dir <;> simp [Seg.zigStart, h, s.range.ordered]

private theorem clamp_mem_of_overlaps {core r : Bar P} {x : P}
    (hx1 : r.lo ≤ x) (hx2 : x ≤ r.hi) (hov : overlaps core r) :
    r.lo ≤ max core.lo (min core.hi x) ∧ max core.lo (min core.hi x) ≤ r.hi := by
  have h1 : core.lo ≤ r.hi := le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
  have h2 : r.lo ≤ core.hi := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
  exact ⟨le_trans (le_min h2 hx1) (le_max_right _ _), max_le h1 (le_trans (min_le_right _ _) hx2)⟩

/-- 底层自动性定理 1：对任意相邻方向交替且共端的底层 `z : Zigzag P`，
只要从 `s` 起的九段同核窗口成立，主干 `Chan.Defs.Level.nineAt z.val.items s` 即自动为 `true`。
本定理依赖 `Zigzag` 的共端与交替前提，不推广至一般的非共端上层段列。 -/
theorem zigzag_window9_imp_nineAt (z : Zigzag P) {s : Nat}
    (hw9 : (Center.window? z.val.items s (s + 9)).isSome = true) :
    nineAt z.val.items s = true := by
  obtain ⟨w9, hw9'⟩ := Option.isSome_iff_exists.mp hw9
  have hwf := win_fields hw9'
  have h9le : s + 9 ≤ z.val.items.length := hwf.2.2
  have hex : z.val.items.extract s (s + 9) = w9.a :: w9.b :: w9.c :: w9.more := hwf.1
  have hget_ext : ∀ (m : Nat) (_ : m < 9),
      (z.val.items.extract s (s + 9))[m]'(by simp [List.extract]; omega) =
        z.val.items[s + m]'(by omega) := by
    intro m _; simp [List.extract]
  have h0_eq : z.val.items[s]'(by omega) = w9.a := by
    have := hget_ext 0 (by omega); simp only [hex, Nat.add_zero] at this; exact this.symm
  have hov_at : ∀ m (_ : 3 ≤ m) (hm2 : m < 9), overlaps w9.core (z.val.items[s + m]'(by omega)).range := by
    intro m hm1 hm2
    have hmlen : w9.more.length = 6 := by
      have := congrArg List.length hex
      simp only [List.extract, List.length_take, List.length_drop, List.length_cons] at this
      omega
    have hmem : z.val.items[s + m]'(by omega) ∈ w9.more := by
      have hidx : m - 3 < w9.more.length := by omega
      have hgetq : (z.val.items.extract s (s + 9))[m]? = some (z.val.items[s + m]'(by omega)) := by
        rw [List.getElem?_eq_getElem (by simp [List.extract]; omega), hget_ext m hm2]
      rw [hex] at hgetq
      have hcons : (w9.a :: w9.b :: w9.c :: w9.more)[m]? = some (w9.more[m - 3]'hidx) := by
        have hm3 : m = (m - 3) + 3 := by omega
        conv_lhs => rw [hm3]
        simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hidx]
      rw [hcons, Option.some.injEq] at hgetq
      rw [← hgetq]; exact List.getElem_mem hidx
    exact w9.extension _ hmem
  obtain ⟨g0, hg0⟩ := coarsen_exists z.val.items .firstSegment (show s < s + 3 by omega) (by omega)
  obtain ⟨g1, hg1⟩ := coarsen_exists z.val.items .firstSegment (show s + 3 < s + 6 by omega) (by omega)
  obtain ⟨g2, hg2⟩ := coarsen_exists z.val.items .firstSegment (show s + 6 < s + 9 by omega) h9le
  set x := (z.val.items[s + 5]'(by omega)).zigEnd
  have hx_eq : x = (z.val.items[s + 6]'(by omega)).zigStart := zigzag_adj_eq z (by omega)
  set p := max w9.core.lo (min w9.core.hi x)
  have hp_core : w9.core.lo ≤ p ∧ p ≤ w9.core.hi :=
    ⟨le_max_left _ _, max_le w9.core.ordered (min_le_left _ _)⟩
  have hg0_p : g0.range.lo ≤ p ∧ p ≤ g0.range.hi := by
    have ha_c := coarsen_contains_mem hg0 (k := s) (le_refl s) (by omega) (by omega)
    rw [h0_eq] at ha_c
    have hcore_in_a : w9.a.range.lo ≤ w9.core.lo ∧ w9.core.hi ≤ w9.a.range.hi :=
      ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (min_le_left _ _) (min_le_left _ _)⟩
    exact ⟨le_trans ha_c.1 (le_trans hcore_in_a.1 hp_core.1),
           le_trans hp_core.2 (le_trans hcore_in_a.2 ha_c.2)⟩
  have hg1_p : g1.range.lo ≤ p ∧ p ≤ g1.range.hi := by
    have h5_p := clamp_mem_of_overlaps (zigEnd_mem_range _).1 (zigEnd_mem_range _).2 (hov_at 5 (by omega) (by omega))
    have h5_c := coarsen_contains_mem hg1 (k := s + 5) (by omega) (by omega) (by omega)
    exact ⟨le_trans h5_c.1 h5_p.1, le_trans h5_p.2 h5_c.2⟩
  have hg2_p : g2.range.lo ≤ p ∧ p ≤ g2.range.hi := by
    have h6_mem := zigStart_mem_range (z.val.items[s + 6]'(by omega))
    rw [← hx_eq] at h6_mem
    have h6_p := clamp_mem_of_overlaps h6_mem.1 h6_mem.2 (hov_at 6 (by omega) (by omega))
    have h6_c := coarsen_contains_mem hg2 (k := s + 6) (by omega) (by omega) (by omega)
    exact ⟨le_trans h6_c.1 h6_p.1, le_trans h6_p.2 h6_c.2⟩
  unfold nineAt
  simp only [hw9, Bool.true_and, hg0, hg1, hg2, overlapsList, List.foldl_cons, List.foldl_nil]
  exact decide_eq_true
    (le_trans (max_le (max_le hg0_p.1 hg1_p.1) hg2_p.1) (le_min (le_min hg0_p.2 hg1_p.2) hg2_p.2))

/-- 底层自动性定理 2：对任意相邻方向交替且共端的底层 `z : Zigzag P`，
只要从 `s` 起的九段同核窗口成立，中组 `[s + 3, s + 6)` 即自动满足 `Center.CanSeedCenter`。
本定理依赖 `Zigzag` 的共端与交替前提，不推广至一般的非共端上层段列。 -/
theorem zigzag_window9_imp_mid_seed (z : Zigzag P) {s : Nat}
    (hw9 : (Center.window? z.val.items s (s + 9)).isSome = true) :
    Center.CanSeedCenter z.val.items (s + 3) = true := by
  obtain ⟨w9, hw9'⟩ := Option.isSome_iff_exists.mp hw9
  have hwf := win_fields hw9'
  have h9le : s + 9 ≤ z.val.items.length := hwf.2.2
  have hex : z.val.items.extract s (s + 9) = w9.a :: w9.b :: w9.c :: w9.more := hwf.1
  have hget_ext : ∀ (m : Nat) (_ : m < 9),
      (z.val.items.extract s (s + 9))[m]'(by simp [List.extract]; omega) =
        z.val.items[s + m]'(by omega) := by
    intro m _; simp [List.extract]
  have h2_eq : z.val.items[s + 2]'(by omega) = w9.c := by
    have := hget_ext 2 (by omega); simp only [hex] at this; exact this.symm
  have hov5 : overlaps w9.core (z.val.items[s + 5]'(by omega)).range := by
    have hmlen : w9.more.length = 6 := by
      have := congrArg List.length hex
      simp only [List.extract, List.length_take, List.length_drop, List.length_cons] at this
      omega
    have hmem : z.val.items[s + 5]'(by omega) ∈ w9.more := by
      have hget := hget_ext 5 (by omega)
      rw [← hget]
      have hcons : (w9.a :: w9.b :: w9.c :: w9.more)[5]'(by simp [hmlen]) = w9.more[2]'(by omega) := rfl
      have hmem' : (z.val.items.extract s (s + 9))[5]'(by simp [List.extract]; omega) = w9.more[2]'(by omega) := by
        simpa only [hex] using hcons
      rw [hmem']; exact List.getElem_mem _
    exact w9.extension _ hmem
  set s2 := z.val.items[s + 2]'(by omega)
  set s3 := z.val.items[s + 3]'(by omega)
  set s4 := z.val.items[s + 4]'(by omega)
  set s5 := z.val.items[s + 5]'(by omega)
  have hd23 : s2.dir ≠ s3.dir := (List.isChain_iff_getElem.mp z.val.alternating) (s + 2) (by omega)
  have hd34 : s3.dir ≠ s4.dir := (List.isChain_iff_getElem.mp z.val.alternating) (s + 3) (by omega)
  have hd45 : s4.dir ≠ s5.dir := (List.isChain_iff_getElem.mp z.val.alternating) (s + 4) (by omega)
  have he23 : s2.zigEnd = s3.zigStart := zigzag_adj_eq z (by omega)
  have he34 : s3.zigEnd = s4.zigStart := zigzag_adj_eq z (by omega)
  have he45 : s4.zigEnd = s5.zigStart := zigzag_adj_eq z (by omega)
  have h5_lo : s5.range.lo ≤ w9.core.hi := le_trans (le_max_right _ _) (le_trans hov5 (min_le_left _ _))
  have h5_hi : w9.core.lo ≤ s5.range.hi := le_trans (le_max_left _ _) (le_trans hov5 (min_le_right _ _))
  have hcore_hi_le_s2 : w9.core.hi ≤ s2.range.hi := by
    rw [show s2 = w9.c from h2_eq]; exact min_le_right _ _
  have hcore_lo_ge_s2 : s2.range.lo ≤ w9.core.lo := by
    rw [show s2 = w9.c from h2_eq]; exact le_max_right _ _
  have hseed3 : (seedBounds s3 s4 s5).1 ≤ (seedBounds s3 s4 s5).2 := by
    simp only [seedBounds, max_le_iff, le_min_iff]
    cases hd2 : s2.dir <;> cases hd3 : s3.dir <;> cases hd4 : s4.dir <;> cases hd5 : s5.dir
    all_goals try exact (hd23 (hd2.trans hd3.symm)).elim
    all_goals try exact (hd34 (hd3.trans hd4.symm)).elim
    all_goals try exact (hd45 (hd4.trans hd5.symm)).elim
    · simp only [Seg.zigEnd, Seg.zigStart, hd2, hd3, hd4, hd5] at he23 he34 he45
      have h33 : s3.range.lo ≤ s3.range.hi := s3.range.ordered
      have h34 : s3.range.lo ≤ s4.range.hi := he34 ▸ s4.range.ordered
      have h35 : s3.range.lo ≤ s5.range.hi := he45 ▸ h34
      have h43 : s4.range.lo ≤ s3.range.hi := he34.symm ▸ s3.range.ordered
      have h44 : s4.range.lo ≤ s4.range.hi := s4.range.ordered
      have h45 : s4.range.lo ≤ s5.range.hi := he45 ▸ s4.range.ordered
      have h53 : s5.range.lo ≤ s3.range.hi := he23 ▸ le_trans h5_lo hcore_hi_le_s2
      have h54 : s5.range.lo ≤ s4.range.hi := he45.symm ▸ s5.range.ordered
      have h55 : s5.range.lo ≤ s5.range.hi := s5.range.ordered
      exact ⟨⟨⟨⟨h33, h43⟩, h53⟩, ⟨⟨h34, h44⟩, h54⟩⟩, ⟨⟨h35, h45⟩, h55⟩⟩
    · simp only [Seg.zigEnd, Seg.zigStart, hd2, hd3, hd4, hd5] at he23 he34 he45
      have h33 : s3.range.lo ≤ s3.range.hi := s3.range.ordered
      have h34 : s3.range.lo ≤ s4.range.hi := he34.symm ▸ s3.range.ordered
      have h35 : s3.range.lo ≤ s5.range.hi := he23 ▸ le_trans hcore_lo_ge_s2 h5_hi
      have h43 : s4.range.lo ≤ s3.range.hi := he34 ▸ s4.range.ordered
      have h44 : s4.range.lo ≤ s4.range.hi := s4.range.ordered
      have h45 : s4.range.lo ≤ s5.range.hi := he45 ▸ s5.range.ordered
      have h53 : s5.range.lo ≤ s3.range.hi := he45.symm ▸ h43
      have h54 : s5.range.lo ≤ s4.range.hi := he45.symm ▸ s4.range.ordered
      have h55 : s5.range.lo ≤ s5.range.hi := s5.range.ordered
      exact ⟨⟨⟨⟨h33, h43⟩, h53⟩, ⟨⟨h34, h44⟩, h54⟩⟩, ⟨⟨h35, h45⟩, h55⟩⟩
  unfold Center.CanSeedCenter
  rw [List.getElem?_eq_getElem (show s + 3 < z.val.items.length by omega),
      List.getElem?_eq_getElem (show s + 3 + 1 < z.val.items.length by omega),
      List.getElem?_eq_getElem (show s + 3 + 2 < z.val.items.length by omega)]
  exact decide_eq_true hseed3

end UpperSeedingAndZigzag

section Level1LowerBound

variable {P : Type u} [LinearOrder P]

private theorem earlyTimingPullback_false_of_le3 (xs : List (Seg P)) (i : Nat) :
    earlyTimingPullback xs i (i + 3) = false := by
  apply Bool.eq_false_iff.mpr; intro hpb
  unfold earlyTimingPullback at hpb; dsimp only at hpb
  obtain ⟨extra, _, hmatch⟩ := List.any_eq_true.mp hpb
  cases hz : Center.window? (xs.take (i + 3)) i (i + 3 + extra) with
  | none => simp [hz] at hmatch
  | some z =>
    simp only [hz] at hmatch
    have hz_start : z.start = i := by
      unfold Center.window? at hz; repeat' (first | split at hz | contradiction)
      simp at hz; subst z; rfl
    have hz_stop : i + 3 ≤ z.stop := by
      unfold Center.stop Center.cover; rw [hz_start]; simp
    cases hu : z.departureIndex? .up (xs.take (i + 3)) with
    | some _ =>
      obtain ⟨_, hget, _⟩ := departureIndex?_up_at_stop hu
      have : (xs.take (i + 3))[z.stop]? = none := List.getElem?_eq_none (by simp; omega)
      rw [this] at hget; contradiction
    | none =>
      cases hd : z.departureIndex? .down (xs.take (i + 3)) with
      | none => simp [hu, hd] at hmatch
      | some _ =>
        obtain ⟨_, hget, _⟩ := departureIndex?_down_at_stop hd
        have : (xs.take (i + 3))[z.stop]? = none := List.getElem?_eq_none (by simp; omega)
        rw [this] at hget; contradiction

private theorem carryNine_no_len3_at_end {xs : List (Seg P)} {past : List Nat} {i sc : Nat}
    (hlen : i + 3 = xs.length) :
    (carryNineRule CarryNineParams.default).rank 0 xs past i (i + 3) ≠ some sc := by
  intro hr
  change carryScore CarryNineParams.default xs past i (i + 3) = some sc at hr
  unfold carryScore at hr
  cases hc : carryClass CarryNineParams.default xs past i (i + 3) with
  | none => simp [hc] at hr
  | some _ =>
    have he' : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
    have ht' : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
    unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd? at hc
    simp only [Option.bind_eq_bind, he', ht', Bool.false_eq_true, ↓reduceIte] at hc
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hc
    | some s =>
      simp only [hs, Option.bind_some] at hc
      have hinfo := firstSeedFrom_info hs
      obtain ⟨_, hzs⟩ := Option.isSome_iff_exists.mp hinfo.2.1
      have h3le := (window?_le_len hzs).2
      have hsi : s = i := by omega
      subst s
      simp only [show ¬ (i + 3 > xs.length) by omega, show ¬ (i + 3 < i + 3) by omega,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        show ¬ (i + 9 ≤ i + 3) by omega, Bool.false_and, earlyTimingPullback_false_of_le3 xs i,
        List.getElem?_eq_none (show xs.length ≤ i + 3 by omega)] at hc
      cases Center.window? xs i (i + 3) <;> simp at hc

private theorem carryNine_no_l1_of_len_le_3 (xs : List (Seg P)) (hlen : xs.length ≤ 3) :
    (carryNineRule CarryNineParams.default).ends 1 xs [] 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨_, helen, hrank⟩ := mem_ends _ 1 xs he
  have hmin3 := carry_minThree 1 xs [] 0 e.1 e.2 hrank
  have he3 : e.1 = 3 := by omega
  have hlen3 : xs.length = 3 := by omega
  have hrank0 : (carryNineRule CarryNineParams.default).rank 0 xs [] 0 3 = some e.2 := by
    rw [he3] at hrank; exact hrank
  exact carryNine_no_len3_at_end (i := 0) (by omega) hrank0

private theorem cleanSplit_no_l1_of_len_le_3 (xs : List (Seg P)) (hlen : xs.length ≤ 3) :
    cleanSplitRule.ends 1 xs [] 0 = [] := by
  have hnot : isCleanNineUpgradeAt xs 0 = false := by
    unfold isCleanNineUpgradeAt
    cases hs : firstSeedFrom xs 0 with
    | none => rfl
    | some s =>
      simp only [Option.any_some]
      apply Bool.eq_false_iff.mpr; intro hcl
      obtain ⟨_, hz9⟩ := Option.isSome_iff_exists.mp (cleanNineAt_imp_window9 hcl)
      have := (window?_le_len hz9).2; omega
  have ⟨hends_eq, _⟩ := winners_eq_of_rank_eq (r1 := cleanSplitRule)
    (r2 := carryNineRule CarryNineParams.default) (k := 1) (xs := xs) (p1 := []) (p2 := []) (i := 0)
    (fun j => (cleanSplit_eq_carry_of_not_cleanNine 1 xs [] 0 j rfl hnot).1)
  rw [hends_eq]
  exact carryNine_no_l1_of_len_le_3 xs hlen

private theorem cleanSplit_no_block_of_len4_window4 {xs : List (Seg P)}
    (hlen : xs.length = 4) (hw4 : (Center.window? xs 0 4).isSome = true) :
    cleanSplitRule.ends 1 xs [] 0 = [] := by
  have hnot : isCleanNineUpgradeAt xs 0 = false := by
    unfold isCleanNineUpgradeAt
    cases hs : firstSeedFrom xs 0 with
    | none => rfl
    | some s =>
      simp only [Option.any_some]
      apply Bool.eq_false_iff.mpr; intro hcl
      obtain ⟨_, hz9⟩ := Option.isSome_iff_exists.mp (cleanNineAt_imp_window9 hcl)
      have := (window?_le_len hz9).2; omega
  obtain ⟨w4, hw4'⟩ := Option.isSome_iff_exists.mp hw4
  have hw3 : (Center.window? xs 0 3).isSome = true := by
    have hwf := win_fields hw4'
    have h3ext : xs.extract 0 3 = [w4.a, w4.b, w4.c] := by
      have htk : (xs.extract 0 4).take 3 = xs.extract 0 3 := by
        simp only [List.extract, List.take_take]; rfl
      rw [← htk, hwf.1]; rfl
    unfold Center.window?
    simp only [show ¬ (3 > xs.length) by omega, ↓reduceIte, h3ext]
    rw [dite_eq_left w4.seed]
    have hempty : ∀ seg ∈ ([] : List (Seg P)),
        overlaps (⟨(seedBounds w4.a w4.b w4.c).1, (seedBounds w4.a w4.b w4.c).2, w4.seed⟩ : Bar P) seg.range := by
      simp
    rw [dite_eq_left hempty]; rfl
  have hs0 : firstSeedFrom xs 0 = some 0 := by
    unfold firstSeedFrom; rw [hlen]
    simp [List.range_succ_eq_map, hw3]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨_, helen, hrank⟩ := mem_ends cleanSplitRule 1 xs he
  have hmin3 := cleanSplit_minThree 1 xs [] 0 e.1 e.2 hrank
  have hrc := (cleanSplit_eq_carry_of_not_cleanNine 1 xs [] 0 e.1 rfl hnot).1.symm.trans hrank
  change carryScore CarryNineParams.default xs [] 0 e.1 = some e.2 at hrc
  unfold carryScore at hrc
  cases hc : carryClass CarryNineParams.default xs [] 0 e.1 with
  | none => simp [hc] at hrc
  | some _ =>
    have he' : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
    have ht' : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
    unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd? at hc
    simp only [Option.bind_eq_bind, he', ht', Bool.false_eq_true, ↓reduceIte, hs0, Option.bind_some] at hc
    have hnopb : earlyTimingPullback xs 0 e.1 = false := by
      apply Bool.eq_false_iff.mpr; intro hpb
      unfold earlyTimingPullback at hpb; dsimp only at hpb
      obtain ⟨extra, _, hmatch⟩ := List.any_eq_true.mp hpb
      cases hz : Center.window? (xs.take e.1) 0 (0 + 3 + extra) with
      | none => simp [hz] at hmatch
      | some z =>
        simp only [hz] at hmatch
        have hstart : z.start = 0 := by
          unfold Center.window? at hz; repeat' (first | split at hz | contradiction)
          simp at hz; subst z; rfl
        have hlen_t : (xs.take e.1).length ≤ 4 := by simp; omega
        have hbad_dep : ∀ (d : Dir) (k : Nat), z.departureIndex? d (xs.take e.1) = some k →
            ∀ n, firstSeedFrom (xs.take e.1) (k + 1) = some n → False := by
          intro d k hdk n hn
          have hp := List.find?_some hdk
          unfold Center.thirdAt at hp
          have hkge : 3 ≤ k := by
            have := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1; omega
          have hi := firstSeedFrom_info hn
          obtain ⟨_, hzn⟩ := Option.isSome_iff_exists.mp hi.2.1
          have := (window?_le_len hzn).2; omega
        cases hdep : (z.departureIndex? .up (xs.take e.1) <|> z.departureIndex? .down (xs.take e.1)) with
        | none => simp [hdep] at hmatch
        | some k =>
          simp only [hdep, Option.bind_some] at hmatch
          cases hn : firstSeedFrom (xs.take e.1) (k + 1) with
          | none => simp [hn] at hmatch
          | some n =>
            cases hu : z.departureIndex? .up (xs.take e.1) with
            | some ku =>
              have hku : ku = k := by simpa [OrElse.orElse, Option.orElse, hu] using hdep
              subst hku; exact hbad_dep .up ku hu n hn
            | none =>
              have hd : z.departureIndex? .down (xs.take e.1) = some k := by
                simpa [OrElse.orElse, Option.orElse, hu] using hdep
              exact hbad_dep .down k hd n hn
    simp only [show ¬ (e.1 > xs.length) by omega, show ¬ (e.1 < 0 + 3) by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show ¬ (0 + 9 ≤ e.1) by omega, Bool.false_and, hnopb] at hc
    rcases (show e.1 = 3 ∨ e.1 = 4 by omega) with he3 | he4
    · rw [he3] at hc
      cases hw3' : Center.window? xs 0 3 with
      | none => simp [hw3'] at hc
      | some _ =>
        cases hx3 : xs[3]? with
        | none => simp [hw3', hx3] at hc
        | some _ =>
          have hext := before_longer hw3' hw4' (by omega) hx3
          simp [hw3', hx3, hext] at hc
    · rw [he4, List.getElem?_eq_none (by omega)] at hc
      cases Center.window? xs 0 4 <;> simp at hc

private theorem zigzag_len_le_12_carry_no_l1 (z : Zigzag P) (hlen : z.val.items.length ≤ 12)
    (dir : CoarseDirPolicy) {rows : List (List Nat)}
    (rc : Run (carryNineRule CarryNineParams.default) dir 0 (Stage.bottom z.val) rows) :
    rows[1]? = none := by
  cases rc with
  | top _ => rfl
  | @next _ _ row0 tail0 lc0 up0 hasc0 hdet0 hrun0 =>
    obtain ⟨t0, hlc0_eq, w0⟩ := blocks_walk _ 0 z.val.items hdet0
    have hsize := walk_size _ 0 z.val.items w0
      (fun p i j sc h => carry_minThree 0 z.val.items p i j sc h) (Nat.zero_le _)
    have hup_len : up0.items.length = t0.length := by
      have hgeom := walk_geometry _ 0 z.val.items dir w0 (Nat.zero_le _)
      obtain ⟨_, _, _, hbs, hblen⟩ := hgeom
      unfold Stage.ascend at hasc0
      split at hasc0
      · contradiction
      · have hidx_eq : row0.map (fun j => (Stage.bottom z.val).raw.idxOf j) = lc0 := by
          cases hm : ((row0.map (fun j => (Stage.bottom z.val).raw.idxOf j)).zip
            (row0.map (fun j => (Stage.bottom z.val).raw.idxOf j)).tail).mapM
            (fun p => BlockRule.coarsen (Stage.bottom z.val).items p.1 p.2 dir) with
          | none => simp [hm] at hasc0
          | some _ => simp [hm] at hasc0; exact hasc0.1
        rw [hidx_eq, hlc0_eq] at hasc0
        dsimp only [Stage.bottom, List.tail_cons] at hasc0
        rw [hbs] at hasc0
        simp only [bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc0
        rw [← hasc0.2]; exact hblen
    cases hrun0 with
    | top _ => rfl
    | @next _ _ _ _ _ _ hasc1 hdet1 _ =>
      exfalso
      have hne1 := initial_nonempty _ 1 hasc1 hdet1
      by_cases hle3 : up0.items.length ≤ 3
      · exact hne1 (carryNine_no_l1_of_len_le_3 up0.items hle3)
      · have ht4 : t0.length = 4 := by omega
        rcases t0 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at ht4
        cases w0 with | step hw1 w1 =>
        cases w1 with | step hw2 w2 =>
        cases w2 with | step hw3 w3 =>
        cases w3 with | step hw4 _ =>
        obtain ⟨_, hm1⟩ := winner_mem _ 0 z.val.items hw1
        obtain ⟨_, hm2⟩ := winner_mem _ 0 z.val.items hw2
        obtain ⟨_, hm3⟩ := winner_mem _ 0 z.val.items hw3
        obtain ⟨_, hm4⟩ := winner_mem _ 0 z.val.items hw4
        have h1 := carry_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm1).2.2
        have h2 := carry_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm2).2.2
        have h3 := carry_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm3).2.2
        have h4 := carry_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm4).2.2
        have hd_le := (mem_ends _ 0 z.val.items hm4).2.1
        have ha3 : a = 3 := by omega
        have hb6 : b = 6 := by omega
        have hc9 : c = 9 := by omega
        have hd12 : d = 12 := by omega
        have hlen12 : z.val.items.length = 12 := by omega
        subst ha3; subst hb6; subst hc9; subst hd12
        exact carryNine_no_len3_at_end (i := 9) (by omega) (mem_ends _ 0 z.val.items hm4).2.2

private theorem zigzag_len_le_12_clean_no_l1 (z : Zigzag P) (hlen : z.val.items.length ≤ 12)
    (dir : CoarseDirPolicy) {rows : List (List Nat)}
    (rc : Run cleanSplitRule dir 0 (Stage.bottom z.val) rows) :
    rows[1]? = none := by
  cases rc with
  | top _ => rfl
  | @next _ _ row0 tail0 lc0 up0 hasc0 hdet0 hrun0 =>
    obtain ⟨t0, hlc0_eq, w0⟩ := blocks_walk _ 0 z.val.items hdet0
    have hsize := walk_size _ 0 z.val.items w0
      (fun p i j sc h => cleanSplit_minThree 0 z.val.items p i j sc h) (Nat.zero_le _)
    have hgeom := walk_geometry _ 0 z.val.items dir w0 (Nat.zero_le _)
    obtain ⟨_, _, bs, hbs, hblen⟩ := hgeom
    have hup_items : up0.items = bs := by
      unfold Stage.ascend at hasc0
      split at hasc0
      · contradiction
      · have hidx_eq : row0.map (fun j => (Stage.bottom z.val).raw.idxOf j) = lc0 := by
          cases hm : ((row0.map (fun j => (Stage.bottom z.val).raw.idxOf j)).zip
            (row0.map (fun j => (Stage.bottom z.val).raw.idxOf j)).tail).mapM
            (fun p => BlockRule.coarsen (Stage.bottom z.val).items p.1 p.2 dir) with
          | none => simp [hm] at hasc0
          | some _ => simp [hm] at hasc0; exact hasc0.1
        rw [hidx_eq, hlc0_eq] at hasc0
        dsimp only [Stage.bottom, List.tail_cons] at hasc0
        rw [hbs] at hasc0
        simp only [bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc0
        rw [← hasc0.2]
    have hup_len : up0.items.length = t0.length := by rw [hup_items, hblen]
    cases hrun0 with
    | top _ => rfl
    | @next _ _ _ _ _ _ hasc1 hdet1 _ =>
      exfalso
      have hne1 := initial_nonempty _ 1 hasc1 hdet1
      by_cases hle3 : up0.items.length ≤ 3
      · exact hne1 (cleanSplit_no_l1_of_len_le_3 up0.items hle3)
      · have ht4 : t0.length = 4 := by omega
        rcases t0 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at ht4
        cases w0 with | step hw1 w1 =>
        cases w1 with | step hw2 w2 =>
        cases w2 with | step hw3 w3 =>
        cases w3 with | step hw4 _ =>
        obtain ⟨sc1, hm1⟩ := winner_mem _ 0 z.val.items hw1
        obtain ⟨_, hm2⟩ := winner_mem _ 0 z.val.items hw2
        obtain ⟨_, hm3⟩ := winner_mem _ 0 z.val.items hw3
        obtain ⟨sc4, hm4⟩ := winner_mem _ 0 z.val.items hw4
        have h1 := cleanSplit_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm1).2.2
        have h2 := cleanSplit_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm2).2.2
        have h3 := cleanSplit_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm3).2.2
        have h4 := cleanSplit_minThree 0 z.val.items _ _ _ _ (mem_ends _ 0 z.val.items hm4).2.2
        have hd_le := (mem_ends _ 0 z.val.items hm4).2.1
        have ha3 : a = 3 := by omega
        have hb6 : b = 6 := by omega
        have hc9 : c = 9 := by omega
        have hd12 : d = 12 := by omega
        have hlen12 : z.val.items.length = 12 := by omega
        subst ha3; subst hb6; subst hc9; subst hd12
        have hr4 := (mem_ends _ 0 z.val.items hm4).2.2
        have hst9 : evalCleanSplitState z.val.items [6, 3, 0] 9 = .last 12 := by
          cases hst : evalCleanSplitState z.val.items [6, 3, 0] 9 with
          | invalid =>
            change cleanSplitScore z.val.items [6, 3, 0] 9 12 = some sc4 at hr4
            unfold cleanSplitScore cleanSplitClass at hr4; simp [hst] at hr4
          | mid _ _ =>
            have hv := evalCleanSplitState_valid z.val.items [6, 3, 0] 9
            rw [hst] at hv
            simp only [CleanSplitState.Valid] at hv
            omega
          | fresh =>
            exfalso
            have hnot9 : isCleanNineUpgradeAt z.val.items 9 = false := by
              unfold isCleanNineUpgradeAt
              cases hs9 : firstSeedFrom z.val.items 9 with
              | none => rfl
              | some s9 =>
                simp only [Option.any_some]
                apply Bool.eq_false_iff.mpr; intro hcl
                obtain ⟨_, hz9⟩ := Option.isSome_iff_exists.mp (cleanNineAt_imp_window9 hcl)
                have := (window?_le_len hz9).2
                have := (firstSeedFrom_info hs9).1; omega
            have hrc := (cleanSplit_eq_carry_of_not_cleanNine 0 z.val.items [6, 3, 0] 9 12 hst hnot9).1.symm.trans hr4
            exact carryNine_no_len3_at_end (i := 9) (by omega) hrc
          | last e3 =>
            have hv := evalCleanSplitState_valid z.val.items [6, 3, 0] 9
            rw [hst] at hv
            simp only [CleanSplitState.Valid] at hv
            have he3 : e3 = 12 := by omega
            subst he3; rfl
        have hst6 : evalCleanSplitState z.val.items [3, 0] 6 = .mid 9 12 := by
          rw [evalCleanSplitState_cons] at hst9
          unfold stepCleanSplitState at hst9
          simp only [show 6 < 9 by omega, show 9 ≤ z.val.items.length by omega,
            decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst9
          cases h6 : evalCleanSplitState z.val.items [3, 0] 6 with
          | invalid => simp [h6] at hst9
          | last _ => simp [h6] at hst9; split at hst9 <;> simp at hst9
          | fresh =>
            simp only [h6] at hst9
            cases hs6 : firstSeedFrom z.val.items 6 with
            | none => simp [hs6] at hst9
            | some _ =>
              simp only [hs6] at hst9
              split at hst9
              · split at hst9 <;> (split at hst9 <;> simp at hst9)
              · split at hst9 <;> simp at hst9
          | mid e2 e3 =>
            simp only [h6] at hst9
            split at hst9
            · rename_i he2
              have h2eq : 9 = e2 := beq_iff_eq.mp he2
              simp only [CleanSplitState.last.injEq] at hst9
              subst h2eq; subst hst9; rfl
            · simp at hst9
        have hst3 : evalCleanSplitState z.val.items [0] 3 = .fresh ∧
            (Center.window? z.val.items 3 12).isSome = true := by
          rw [evalCleanSplitState_cons] at hst6
          unfold stepCleanSplitState at hst6
          simp only [show 3 < 6 by omega, show 6 ≤ z.val.items.length by omega,
            decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst6
          cases h3' : evalCleanSplitState z.val.items [0] 3 with
          | invalid => simp [h3'] at hst6
          | mid _ _ => simp [h3'] at hst6; split at hst6 <;> simp at hst6
          | last _ => simp [h3'] at hst6; split at hst6 <;> simp at hst6
          | fresh =>
            simp only [h3'] at hst6
            cases hs3 : firstSeedFrom z.val.items 3 with
            | none => simp [hs3] at hst6
            | some s3 =>
              simp only [hs3] at hst6
              split at hst6
              · rename_i hw9_3
                split at hst6
                · split at hst6
                  · rename_i h6s3
                    have hs3_eq : s3 = 3 := by have := beq_iff_eq.mp h6s3; omega
                    subst hs3_eq
                    exact ⟨rfl, hw9_3⟩
                  · simp at hst6
                · split at hst6 <;> simp at hst6
              · split at hst6 <;> simp at hst6
        obtain ⟨hst3_fresh, hw3_12⟩ := hst3
        have hr1 := (mem_ends _ 0 z.val.items hm1).2.2
        have hnot0 : isCleanNineUpgradeAt z.val.items 0 = false := by
          by_contra ht0
          have htr : isCleanNineUpgradeAt z.val.items 0 = true := by simpa using ht0
          unfold isCleanNineUpgradeAt at htr
          cases hs0 : firstSeedFrom z.val.items 0 with
          | none => simp [hs0] at htr
          | some s0 =>
            simp only [hs0, Option.any_some] at htr
            have hhw9 := cleanNineAt_imp_window9 htr
            rw [evalCleanSplitState_cons] at hst3_fresh
            change stepCleanSplitState z.val.items .fresh 0 3 = .fresh at hst3_fresh
            unfold stepCleanSplitState at hst3_fresh
            simp only [show 0 < 3 by omega, show 3 ≤ z.val.items.length by omega,
              decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hs0, hhw9, htr] at hst3_fresh
            split at hst3_fresh <;> simp at hst3_fresh
        have hrc1 := (cleanSplit_eq_carry_of_not_cleanNine 0 z.val.items [] 0 3 rfl hnot0).1.symm.trans hr1
        have hbrk0 : ∃ z0 : Center P, Center.window? z.val.items 0 3 = some z0 ∧
            ¬ z0.extendsWith (z.val.items[3]'(by omega)) := by
          change carryScore CarryNineParams.default z.val.items [] 0 3 = some sc1 at hrc1
          unfold carryScore at hrc1
          cases hc1 : carryClass CarryNineParams.default z.val.items [] 0 3 with
          | none => simp [hc1] at hrc1
          | some _ =>
            have he' : (EntryPolicy.mayIncludeFirst == EntryPolicy.requireEntry) = false := rfl
            have ht' : (TimingPolicy.coreBroken == TimingPolicy.seeded) = false := rfl
            unfold carryClass carrySeed? carryStart CarryNineParams.default CarryNineParams.carryBound nineEnd? at hc1
            simp only [Option.bind_eq_bind, he', ht', Bool.false_eq_true, ↓reduceIte] at hc1
            cases hs0 : firstSeedFrom z.val.items 0 with
            | none => simp [hs0] at hc1
            | some s0 =>
              simp only [hs0, Option.bind_some] at hc1
              split at hc1
              · contradiction
              · rename_i hok
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hok
                have hs0_0 : s0 = 0 := by omega
                subst hs0_0
                simp only [show ¬ (0 + 9 ≤ 3) by omega, decide_false, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, earlyTimingPullback_false_of_le3 z.val.items 0,
                  List.getElem?_eq_getElem (show 3 < z.val.items.length by omega)] at hc1
                cases hw03 : Center.window? z.val.items 0 3 with
                | none => simp [hw03] at hc1
                | some z0 =>
                  simp only [hw03] at hc1
                  split at hc1
                  · rename_i hne'; exact ⟨z0, rfl, of_decide_eq_true hne'⟩
                  · contradiction
        obtain ⟨z0, hz0, hnoext3⟩ := hbrk0
        obtain ⟨w9, hw9'⟩ := Option.isSome_iff_exists.mp hw3_12
        have hwf0 := win_fields hz0
        have hwf9 := win_fields hw9'
        have hs2_eq : z.val.items[2]'(by omega) = z0.c := by
          have hget : (z.val.items.extract 0 3)[2]? = some (z.val.items[2]'(by omega)) := by
            rw [List.getElem?_eq_getElem (by simp [List.extract]; omega)]; simp [List.extract]
          rw [hwf0.1] at hget
          exact (Option.some.inj hget).symm
        have hs3_eq : z.val.items[3]'(by omega) = w9.a := by
          have hget : (z.val.items.extract 3 12)[0]? = some (z.val.items[3]'(by omega)) := by
            rw [List.getElem?_eq_getElem (by simp [List.extract]; omega)]; simp [List.extract]
          rw [hwf9.1] at hget
          exact (Option.some.inj hget).symm
        set seg2 := z.val.items[2]'(by omega)
        set seg3 := z.val.items[3]'(by omega)
        have hseg3_in_seg2 : seg2.range.contains seg3.range := by
          have hd23 : seg2.dir ≠ seg3.dir := (List.isChain_iff_getElem.mp z.val.alternating) 2 (by omega)
          have he23 : seg2.zigEnd = seg3.zigStart := zigzag_adj_eq z (by omega)
          have hcore0_in_2 : seg2.range.lo ≤ z0.core.lo ∧ z0.core.hi ≤ seg2.range.hi := by
            rw [show seg2 = z0.c from hs2_eq]
            exact ⟨le_max_right _ _, min_le_right _ _⟩
          have hsep : z0.core.hi < seg3.range.lo ∨ seg3.range.hi < z0.core.lo := by
            by_cases h1 : z0.core.hi < seg3.range.lo
            · exact Or.inl h1
            · by_cases h2 : seg3.range.hi < z0.core.lo
              · exact Or.inr h2
              · exfalso
                apply hnoext3
                exact max_le (le_min z0.core.ordered (not_lt.mp h2))
                  (le_min (not_lt.mp h1) seg3.range.ordered)
          cases hd2 : seg2.dir <;> cases hd3 : seg3.dir
          · exact (hd23 (hd2.trans hd3.symm)).elim
          · simp only [Seg.zigEnd, Seg.zigStart, hd2, hd3] at he23
            rcases hsep with hhi | hlo
            · exact ⟨le_trans hcore0_in_2.1 (le_trans z0.core.ordered (le_of_lt hhi)), le_of_eq he23.symm⟩
            · exact False.elim (not_lt.mpr (he23 ▸ le_trans z0.core.ordered hcore0_in_2.2) hlo)
          · simp only [Seg.zigEnd, Seg.zigStart, hd2, hd3] at he23
            rcases hsep with hhi | hlo
            · exact False.elim (not_lt.mpr (he23 ▸ le_trans hcore0_in_2.1 z0.core.ordered) hhi)
            · exact ⟨le_of_eq he23, le_trans (le_of_lt hlo) (le_trans z0.core.ordered hcore0_in_2.2)⟩
          · exact (hd23 (hd2.trans hd3.symm)).elim
        simp only [List.zip_cons_cons, List.zip_nil_right,
          List.mapM_cons, List.mapM_nil, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hbs
        obtain ⟨g0, hg0, _, ⟨g1, hg1, _, ⟨g2, hg2, _, ⟨g3, hg3, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hbs
        have hcore9_in_seg3 : seg3.range.contains w9.core := by
          rw [show seg3 = w9.a from hs3_eq]
          exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (min_le_left _ _) (min_le_left _ _)⟩
        have hg0_core9 : g0.range.contains w9.core := by
          have h2c := coarsen_contains_mem hg0 (k := 2) (by omega) (by omega) (by omega)
          exact ⟨le_trans h2c.1 (le_trans hseg3_in_seg2.1 hcore9_in_seg3.1),
                 le_trans hcore9_in_seg3.2 (le_trans hseg3_in_seg2.2 h2c.2)⟩
        have hg1_core9 : g1.range.contains w9.core := by
          have h3c := coarsen_contains_mem hg1 (k := 3) (by omega) (by omega) (by omega)
          exact ⟨le_trans h3c.1 hcore9_in_seg3.1, le_trans hcore9_in_seg3.2 h3c.2⟩
        have hov_at9 : ∀ m (_ : 3 ≤ m) (hm2 : m < 9), overlaps w9.core (z.val.items[3 + m]'(by omega)).range := by
          intro m hm1 hm2
          have hmlen : w9.more.length = 6 := by
            have := congrArg List.length hwf9.1
            simp only [Center.cover, List.extract, List.length_take, List.length_drop, List.length_cons] at this
            omega
          have hmem : z.val.items[3 + m]'(by omega) ∈ w9.more := by
            have hidx : m - 3 < w9.more.length := by omega
            have hgetq : (z.val.items.extract 3 12)[m]? = some (z.val.items[3 + m]'(by omega)) := by
              rw [List.getElem?_eq_getElem (by simp [List.extract]; omega)]; simp [List.extract]
            rw [hwf9.1] at hgetq
            have hcons : (w9.a :: w9.b :: w9.c :: w9.more)[m]? = some (w9.more[m - 3]'hidx) := by
              have hm3 : m = (m - 3) + 3 := by omega
              conv_lhs => rw [hm3]
              simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hidx]
            change (w9.a :: w9.b :: w9.c :: w9.more)[m]? = _ at hgetq
            rw [hcons, Option.some.injEq] at hgetq
            rw [← hgetq]; exact List.getElem_mem hidx
          exact w9.extension _ hmem
        set x89 := (z.val.items[8]'(by omega)).zigEnd
        have hx89 : x89 = (z.val.items[9]'(by omega)).zigStart := zigzag_adj_eq z (by omega)
        set p := max w9.core.lo (min w9.core.hi x89)
        have hp_core : w9.core.lo ≤ p ∧ p ≤ w9.core.hi :=
          ⟨le_max_left _ _, max_le w9.core.ordered (min_le_left _ _)⟩
        have hp_g0 : g0.range.lo ≤ p ∧ p ≤ g0.range.hi :=
          ⟨le_trans hg0_core9.1 hp_core.1, le_trans hp_core.2 hg0_core9.2⟩
        have hp_g1 : g1.range.lo ≤ p ∧ p ≤ g1.range.hi :=
          ⟨le_trans hg1_core9.1 hp_core.1, le_trans hp_core.2 hg1_core9.2⟩
        have hp_g2 : g2.range.lo ≤ p ∧ p ≤ g2.range.hi := by
          have h8p := clamp_mem_of_overlaps (zigEnd_mem_range _).1 (zigEnd_mem_range _).2 (hov_at9 5 (by omega) (by omega))
          have h8c := coarsen_contains_mem hg2 (k := 8) (by omega) (by omega) (by omega)
          exact ⟨le_trans h8c.1 h8p.1, le_trans h8p.2 h8c.2⟩
        have hp_g3 : g3.range.lo ≤ p ∧ p ≤ g3.range.hi := by
          have h9m := zigStart_mem_range (z.val.items[9]'(by omega))
          rw [← hx89] at h9m
          have h9p := clamp_mem_of_overlaps h9m.1 h9m.2 (hov_at9 6 (by omega) (by omega))
          have h9c := coarsen_contains_mem hg3 (k := 9) (by omega) (by omega) (by omega)
          exact ⟨le_trans h9c.1 h9p.1, le_trans h9p.2 h9c.2⟩
        have hseed012 : (seedBounds g0 g1 g2).1 ≤ (seedBounds g0 g1 g2).2 := by
          simp only [seedBounds]
          exact le_trans (max_le (max_le hp_g0.1 hp_g1.1) hp_g2.1) (le_min (le_min hp_g0.2 hp_g1.2) hp_g2.2)
        have hov3 : overlaps (⟨(seedBounds g0 g1 g2).1, (seedBounds g0 g1 g2).2, hseed012⟩ : Bar P) g3.range := by
          unfold overlaps
          simp only [seedBounds]
          exact le_trans (max_le (max_le (max_le hp_g0.1 hp_g1.1) hp_g2.1) hp_g3.1)
            (le_min (le_min (le_min hp_g0.2 hp_g1.2) hp_g2.2) hp_g3.2)
        have hw4_up : (Center.window? up0.items 0 4).isSome = true := by
          rw [hup_items]
          unfold Center.window?
          have hlen4 : ¬ (4 > ([g0, g1, g2, g3] : List (Seg P)).length) := by simp
          have hex4 : ([g0, g1, g2, g3] : List (Seg P)).extract 0 4 = [g0, g1, g2, g3] := rfl
          simp only [hlen4, ↓reduceIte, hex4]
          rw [dite_eq_left hseed012]
          have hall3 : ∀ seg ∈ ([g3] : List (Seg P)),
              overlaps (⟨(seedBounds g0 g1 g2).1, (seedBounds g0 g1 g2).2, hseed012⟩ : Bar P) seg.range := by
            intro seg hseg; simp at hseg; subst hseg; exact hov3
          rw [dite_eq_left hall3]; rfl
        exact hne1 (cleanSplit_no_block_of_len4_window4 (by rw [hup_items]; rfl) hw4_up)

/-- 第 1 层切点行长度下界定理：对任意线性序价格载体 `P : Type u`、长度不超过 12 的任意
共端交替底层 `z : Zigzag P` 与任意粗化方向策略 `dir`，现行默认档与 `cleanSplitRule` 的规范塔
均不产生第 1 层切点行（`cuts[1]? = none`，不排除顶层可成核）。 -/
theorem zigzag_len_le_12_no_l1_cuts (z : Zigzag P) (hlen : z.val.items.length ≤ 12)
    (dir : CoarseDirPolicy)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir z.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir z.val) :
    tCarry.val.cuts[1]? = none ∧ tClean.val.cuts[1]? = none :=
  ⟨zigzag_len_le_12_carry_no_l1 z hlen dir (run_of_localCanonical tCarry.val tCarry.property.2),
   zigzag_len_le_12_clean_no_l1 z hlen dir (run_of_localCanonical tClean.val tClean.property.2)⟩

end Level1LowerBound

end Chan.Proofs.CleanSplit
