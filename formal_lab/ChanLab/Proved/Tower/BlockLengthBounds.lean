module

public import ChanLab.Proved.Tower.DepartureAuto
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.CenterBasics
import Chan.Proofs.SameLevelSearchLead
import Chan.Proofs.OrderIntervals

/-!
# 默认九段规则的块长上界定理（#2634 猜想 1）

本模块围绕默认九段规则 `R := carryNineRule CarryNineParams.default`，证明共端交替段列
`Zigzag` 上的全套块长上界定理：

1. **首成核位置有界**（`zigzag_firstSeedFrom_le_succ`）：由主线 `zigzag_seed_or_next_seed`，
   若 `firstSeedFrom xs i = some seed`，必有 `seed = i ∨ seed = i + 1`；
2. **共端九段必升级（一维 Helly 推论）**（`nineAt_of_window_nine_joined` /
   `zigzag_nineAt_of_window_nine`）：只要 `Center.window? xs seed (seed + 9) = some z` 且第 6、7 段
   `xs[seed + 5]` 与 `xs[seed + 6]` 共端，三个三段凸包两两相交从而必有公共交，
   故 `nineAt xs seed = true`。因此 `Zigzag` 上**不存在普通九段封顶块**；
3. **普通块块长上界**：
   - 一般段列只要 `firstSeedFrom xs i = some seed` 且 `seed ≤ i + 1`，任何普通块
     （`carryScore = some 0`）满足 `3 ≤ j - i ≤ 10`，且 `j - i = 10` 只在 `seed = i + 1`
     且 `j = seed + 9` 九段封顶时出现；
   - 在 `Zigzag` 上结合第 2 条，普通块块长严格收紧到 **`3 ≤ j - i ≤ 9`**
     （同时蕴含 `3 ≤ j - i ≤ 10` 且 `j - i = 10` 永不出现）；
4. **升级块块长紧上界 `L = 19`**（`zigzag_upgrade_block_length_le_19` /
   `zigzag_winner_upgrade_length_bounds`）：在 `Zigzag` 上，任意评分 1 或 2 的升级块
   （等价于 `carryClass = some 1`）均满足 **`3 ≤ j - i ≤ 19`**。
   等号仅在 `seed = i + 1`、前枢长 8（`z.stop = seed + 8`）、离开 `k = z.stop - 1`、
   后枢首成核 `n = k + 2 = seed + 9`、后枢长 9（`j = n + 9 = i + 19`）时达到，
   紧性见证见 `ShapeCases.lean`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.SameLevelSearchLead Chan.Proofs.OrderIntervals

universe u

@[expose] public section

/-- `Zigzag` 的任意前缀仍是 `Zigzag`。 -/
def zigzagTake {P : Type u} [LinearOrder P] (zz : Zigzag P) (n : Nat) : Zigzag P :=
  ⟨⟨zz.toAltSeq.items.take n,
    List.isChain_iff_getElem.mpr fun i hi => by
      simp only [List.length_take] at hi
      have hi1 : i + 1 < zz.toAltSeq.items.length := by omega
      simpa [List.getElem_take] using
        (List.isChain_iff_getElem.mp zz.toAltSeq.alternating) i hi1⟩,
   by
     intro p hp
     rw [List.mem_iff_getElem] at hp
     obtain ⟨i, hi, rfl⟩ := hp
     simp only [List.length_zip, List.length_tail, List.length_take] at hi
     have hi1 : i + 1 < zz.toAltSeq.items.length := by omega
     have hja := zigzag_joinedAltPair zz hi1
     simpa [List.getElem_zip, List.getElem_tail, List.getElem_take] using hja.2⟩

end

public section

variable {P : Type u} [LinearOrder P]

/-- `Center.window? xs s (s + 3)` 存在等价于 `CanSeedCenter xs s = true`。 -/
theorem window3_isSome_iff_canSeed (xs : List (Seg P)) (s : Nat) :
    (Center.window? xs s (s + 3)).isSome = Center.CanSeedCenter xs s := by
  unfold Center.window? Center.CanSeedCenter
  by_cases hlen : s + 3 ≤ xs.length
  · have hnot : ¬ (s + 3 > xs.length) := by omega
    have h0 : xs[s]? = some (xs[s]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h1 : xs[s + 1]? = some (xs[s + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h2 : xs[s + 2]? = some (xs[s + 2]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hext : xs.extract s (s + 3) =
        [xs[s]'(by omega), xs[s + 1]'(by omega), xs[s + 2]'(by omega)] := by
      rw [List.extract_eq_take_drop]
      have hsub : s + 3 - s = 3 := by omega
      rw [hsub]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro idx hi1 hi2
        have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by simp at hi2; omega
        rcases this with rfl | rfl | rfl <;>
          simp [List.getElem_take, List.getElem_drop]
    simp only [hnot, ↓reduceIte, hext, h0, h1, h2]
    by_cases hk : (Center.seedBounds (xs[s]'(by omega)) (xs[s + 1]'(by omega))
        (xs[s + 2]'(by omega))).1 ≤
        (Center.seedBounds (xs[s]'(by omega)) (xs[s + 1]'(by omega))
        (xs[s + 2]'(by omega))).2
    · simp [hk]
    · simp [hk]
  · have hgt : s + 3 > xs.length := by omega
    have h2 : xs[s + 2]? = none := List.getElem?_eq_none (by omega)
    simp [hgt, h2]

/-- `firstSeedFrom xs start = some seed` 的基本性质：`start ≤ seed`、`seed + 3 ≤ xs.length`，
且任何更早的位置 `t ∈ [start, seed)` 均不能三段成核。 -/
theorem firstSeedFrom_props {xs : List (Seg P)} {start seed : Nat}
    (h : firstSeedFrom xs start = some seed) :
    start ≤ seed ∧ seed + 3 ≤ xs.length ∧ (Center.window? xs seed (seed + 3)).isSome = true ∧
      ∀ t, start ≤ t → t < seed → (Center.window? xs t (t + 3)).isSome = false := by
  unfold firstSeedFrom at h
  have hsome := List.find?_some h
  have hmem := List.mem_of_find?_eq_some h
  rw [List.mem_map] at hmem
  obtain ⟨off, hoff, rfl⟩ := hmem
  rw [List.mem_range] at hoff
  have hle : start + off + 3 ≤ xs.length := by
    cases hw : Center.window? xs (start + off) (start + off + 3) with
    | none => simp [hw] at hsome
    | some z => exact (window?_info hw).2.2.2.1
  refine ⟨by omega, hle, hsome, ?_⟩
  intro t ht1 ht2
  have hres := List.find?_eq_some_iff_append.mp h
  obtain ⟨_, as, bs, heq, hbefore⟩ := hres
  have hlen_as : as.length = off := by
    have hopt := congrArg (·[as.length]?) heq
    have hlt_map : as.length < ((List.range (xs.length - start)).map (start + ·)).length := by
      rw [heq]; simp
    have hl : ((List.range (xs.length - start)).map (start + ·))[as.length]? =
        some (start + as.length) := by
      rw [List.getElem?_eq_getElem hlt_map]
      simp [List.getElem_map, List.getElem_range]
    have hr : (as ++ (start + off) :: bs)[as.length]? = some (start + off) := by
      simp
    rw [hl, hr] at hopt
    injection hopt with hval
    omega
  have ht_in_as : t ∈ as := by
    have hlt_as : t - start < as.length := by omega
    have hopt := congrArg (·[t - start]?) heq
    have hl : ((List.range (xs.length - start)).map (start + ·))[t - start]? = some t := by
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, Option.some.injEq]
      omega
    have hr : (as ++ (start + off) :: bs)[t - start]? = some (as[t - start]'hlt_as) := by
      rw [List.getElem?_append_left hlt_as, List.getElem?_eq_getElem hlt_as]
    rw [hl, hr] at hopt
    injection hopt with hval
    rw [hval]
    exact List.getElem_mem hlt_as
  cases hw : (Center.window? xs t (t + 3)).isSome with
  | false => rfl
  | true =>
    have hb := hbefore t ht_in_as
    rw [hw] at hb
    cases hb

/-- **首成核位置定理（`Zigzag`）**：若 `firstSeedFrom zz.toAltSeq.items i = some seed`，
则必有 `seed = i ∨ seed = i + 1`。 -/
theorem zigzag_firstSeedFrom_le_succ (zz : Zigzag P) {i seed : Nat}
    (h : firstSeedFrom zz.toAltSeq.items i = some seed) :
    seed = i ∨ seed = i + 1 := by
  obtain ⟨hge, hlen, _, hbefore⟩ := firstSeedFrom_props h
  by_cases h0 : seed = i
  · exact Or.inl h0
  · by_cases h1 : seed = i + 1
    · exact Or.inr h1
    · have h4 : i + 4 ≤ zz.val.items.length := by
        change i + 4 ≤ zz.toAltSeq.items.length; omega
      rcases zigzag_seed_or_next_seed zz h4 with hc0 | hc1
      · have hw0 : (Center.window? zz.toAltSeq.items i (i + 3)).isSome = true := by
          rw [window3_isSome_iff_canSeed]; exact hc0
        have hf0 := hbefore i le_rfl (by omega)
        rw [hw0] at hf0; cases hf0
      · have hw1 : (Center.window? zz.toAltSeq.items (i + 1) (i + 1 + 3)).isSome = true := by
          rw [window3_isSome_iff_canSeed]; exact hc1
        have hf1 := hbefore (i + 1) (by omega) (by omega)
        rw [hw1] at hf1; cases hf1

/-- 辅助引理：三个闭区间两两重叠时，必有公共交（一维 Helly 定理）。 -/
theorem overlapsList_three_of_pairwise {a b c : Bar P}
    (hab : overlaps a b) (hac : overlaps a c) (hbc : overlaps b c) :
    overlapsList a [b, c] := by
  unfold overlapsList
  simp only [List.foldl_cons, List.foldl_nil]
  have h1 : a.lo ≤ a.hi := a.ordered
  have h2 : b.lo ≤ b.hi := b.ordered
  have h3 : c.lo ≤ c.hi := c.ordered
  have hab1 : a.lo ≤ b.hi := le_trans (le_max_left _ _) (le_trans hab (min_le_right _ _))
  have hab2 : b.lo ≤ a.hi := le_trans (le_max_right _ _) (le_trans hab (min_le_left _ _))
  have hac1 : a.lo ≤ c.hi := le_trans (le_max_left _ _) (le_trans hac (min_le_right _ _))
  have hac2 : c.lo ≤ a.hi := le_trans (le_max_right _ _) (le_trans hac (min_le_left _ _))
  have hbc1 : b.lo ≤ c.hi := le_trans (le_max_left _ _) (le_trans hbc (min_le_right _ _))
  have hbc2 : c.lo ≤ b.hi := le_trans (le_max_right _ _) (le_trans hbc (min_le_left _ _))
  exact max_le (max_le (le_min (le_min h1 hab1) hac1) (le_min (le_min hab2 h2) hbc1))
    (le_min (le_min hac2 hbc2) h3)

/-- 辅助引理：三段粗化后的包络包含其中任意一段的区间。 -/
theorem coarsen_three_contains {xs : List (Seg P)} {s : Nat} (hlen : s + 3 ≤ xs.length)
    (dir : CoarseDirPolicy) :
    ∃ seg, BlockRule.coarsen xs s (s + 3) dir = some seg ∧
      seg.range.contains (xs[s]'(by omega)).range ∧
      seg.range.contains (xs[s + 1]'(by omega)).range ∧
      seg.range.contains (xs[s + 2]'(by omega)).range := by
  have hext : xs.extract s (s + 3) =
      [xs[s]'(by omega), xs[s + 1]'(by omega), xs[s + 2]'(by omega)] := by
    rw [List.extract_eq_take_drop]
    have hsub : s + 3 - s = 3 := by omega
    rw [hsub]
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop]; omega
    · intro idx hi1 hi2
      have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by simp at hi2; omega
      rcases this with rfl | rfl | rfl <;>
        simp [List.getElem_take, List.getElem_drop]
  unfold BlockRule.coarsen
  have hcond : s < s + 3 ∧ s + 3 ≤ xs.length := ⟨by omega, hlen⟩
  simp only [hcond, and_self, ↓reduceIte, hext, List.map_cons, List.map_nil]
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;>
    simp only [Bar.contains, hullInterval, List.foldl_cons, List.foldl_nil]
  · exact ⟨le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (le_max_left _ _) (le_max_left _ _)⟩
  · exact ⟨le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- **共端九段必升级定理（一维 Helly 推论）**：
只要 `Center.window? xs seed (seed + 9) = some z` 且第 6、7 段 `xs[seed + 5]` 与 `xs[seed + 6]`
共端（`zigEnd = zigStart`），则 `nineAt xs seed = true`。
由此，九段延伸窗口在共端段列上必然归为升级块，绝不退化为普通九段封顶块。 -/
theorem nineAt_of_window_nine_joined {xs : List (Seg P)} {seed : Nat} {z : Center P}
    (hw : Center.window? xs seed (seed + 9) = some z)
    (hjoin : (xs[seed + 5]'(by have := (window?_info hw).2.2.2.1; omega)).zigEnd =
      (xs[seed + 6]'(by have := (window?_info hw).2.2.2.1; omega)).zigStart) :
    nineAt xs seed = true := by
  have hlen := (window?_info hw).2.2.2.1
  obtain ⟨a, ha, ha0, _, _⟩ := coarsen_three_contains (xs := xs) (s := seed) (by omega) .firstSegment
  obtain ⟨b, hb, hb0, _, hb2⟩ := coarsen_three_contains (xs := xs) (s := seed + 3) (by omega) .firstSegment
  obtain ⟨c, hc, hc0, _, _⟩ := coarsen_three_contains (xs := xs) (s := seed + 6) (by omega) .firstSegment
  have hcore_in_a : a.range.contains z.core := by
    have hcov := (window?_info hw).2.2.2.2
    have h0 : z.a = xs[seed]'(by omega) := by
      have hget : z.cover[0]? = (xs.extract seed (seed + 9))[0]? := congrArg (·[0]?) hcov.symm
      rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
          List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at hget
      simpa [Center.cover, List.getElem_take, List.getElem_drop] using Option.some.inj hget
    have hcore_sub_za : z.a.range.contains z.core :=
      (Chan.Proofs.CenterBasics.seed_contains_core z).1
    rw [h0] at hcore_sub_za
    exact ⟨le_trans ha0.1 hcore_sub_za.1, le_trans hcore_sub_za.2 ha0.2⟩
  have hov_b_core : overlaps z.core (xs[seed + 3]'(by omega)).range := by
    obtain ⟨s, hs, _, hov⟩ := window?_getElem?_overlaps hw (t := seed + 3) (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at hs
    cases hs; exact hov
  have hov_c_core : overlaps z.core (xs[seed + 6]'(by omega)).range := by
    obtain ⟨s, hs, _, hov⟩ := window?_getElem?_overlaps hw (t := seed + 6) (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at hs
    cases hs; exact hov
  have hab : overlaps a.range b.range := by
    unfold overlaps at hov_b_core ⊢
    exact le_trans (max_le_max hcore_in_a.1 hb0.1)
      (le_trans hov_b_core (min_le_min hcore_in_a.2 hb0.2))
  have hac : overlaps a.range c.range := by
    unfold overlaps at hov_c_core ⊢
    exact le_trans (max_le_max hcore_in_a.1 hc0.1)
      (le_trans hov_c_core (min_le_min hcore_in_a.2 hc0.2))
  have hbc : overlaps b.range c.range := by
    let p := (xs[seed + 5]'(by omega)).zigEnd
    have hp5 : (xs[seed + 5]'(by omega)).range.lo ≤ p ∧ p ≤ (xs[seed + 5]'(by omega)).range.hi := by
      dsimp [p, Seg.zigEnd]
      cases (xs[seed + 5]'(by omega)).dir
      · exact ⟨(xs[seed + 5]'(by omega)).range.ordered, le_rfl⟩
      · exact ⟨le_rfl, (xs[seed + 5]'(by omega)).range.ordered⟩
    have hp6 : (xs[seed + 6]'(by omega)).range.lo ≤ p ∧ p ≤ (xs[seed + 6]'(by omega)).range.hi := by
      dsimp [p]
      rw [hjoin]
      dsimp [Seg.zigStart]
      cases (xs[seed + 6]'(by omega)).dir
      · exact ⟨le_rfl, (xs[seed + 6]'(by omega)).range.ordered⟩
      · exact ⟨(xs[seed + 6]'(by omega)).range.ordered, le_rfl⟩
    have hpb : b.range.lo ≤ p ∧ p ≤ b.range.hi :=
      ⟨le_trans hb2.1 hp5.1, le_trans hp5.2 hb2.2⟩
    have hpc : c.range.lo ≤ p ∧ p ≤ c.range.hi :=
      ⟨le_trans hc0.1 hp6.1, le_trans hp6.2 hc0.2⟩
    unfold overlaps
    exact max_le (le_trans hpb.1 (le_min hpb.2 hpc.2)) (le_trans hpc.1 (le_min hpb.2 hpc.2))
  unfold nineAt
  have h6 : seed + 3 + 3 = seed + 6 := by omega
  have h9 : seed + 6 + 3 = seed + 9 := by omega
  rw [h6] at hb
  rw [h9] at hc
  simp only [hw, Option.isSome_some, Bool.true_and, ha, hb, hc, decide_eq_true_eq]
  exact overlapsList_three_of_pairwise hab hac hbc

/-- `Zigzag` 特化：九段同核窗口必满足 `nineAt xs seed = true`。 -/
theorem zigzag_nineAt_of_window_nine (zz : Zigzag P) {seed : Nat} {z : Center P}
    (hw : Center.window? zz.toAltSeq.items seed (seed + 9) = some z) :
    nineAt zz.toAltSeq.items seed = true := by
  have hlen := (window?_info hw).2.2.2.1
  have hja := zigzag_joinedAltPair zz (i := seed + 5) (by omega)
  exact nineAt_of_window_nine_joined hw hja.2

/-- 辅助引理：默认参数的 `carryStart` 为恒等、`carrySeed?` 即 `firstSeedFrom`。 -/
theorem carrySeed?_default_eq (xs : List (Seg P)) (i : Nat) :
    carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default i) =
      firstSeedFrom xs i := rfl

/-- 辅助引理：`carryScore p xs past i j = some 0` 等价于 `carryClass p xs past i j = some 0`。 -/
theorem carryScore_eq_zero_iff (p : CarryNineParams) (xs : List (Seg P)) (past : List Nat)
    (i j : Nat) :
    carryScore p xs past i j = some 0 ↔ carryClass p xs past i j = some 0 := by
  unfold carryScore
  cases hc : carryClass p xs past i j with
  | none => simp
  | some c =>
    cases c with
    | zero => simp
    | succ c' =>
      cases c' with
      | zero =>
        by_cases h : (List.range j).any (fun t => carryClass p xs past i t == some 1) <;> simp [h]
      | succ _ => simp

/-- 辅助引理：`carryScore = some 1 ∨ some 2` 等价于 `carryClass = some 1`。 -/
theorem carryScore_upgrade_iff (p : CarryNineParams) (xs : List (Seg P)) (past : List Nat)
    (i j : Nat) :
    (carryScore p xs past i j = some 1 ∨ carryScore p xs past i j = some 2) ↔
      carryClass p xs past i j = some 1 := by
  unfold carryScore
  cases hc : carryClass p xs past i j with
  | none => simp
  | some c =>
    cases c with
    | zero => simp
    | succ c' =>
      cases c' with
      | zero =>
        by_cases h : (List.range j).any (fun t => carryClass p xs past i t == some 1) <;> simp [h]
      | succ _ => simp

/-- **猜想 1 普通块一般上界（仅需 `seed ≤ i + 1`）**：
对默认九段规则，若 `firstSeedFrom xs i = some seed` 且 `seed ≤ i + 1`，
则任意普通候选块（`carryScore = some 0`）满足 `3 ≤ j - i ≤ 10`，
且 `j - i = 10` 只在 `seed = i + 1` 且 `j = seed + 9` 九段封顶时出现。 -/
theorem ordinary_block_length_le_ten_of_seed_le_succ {xs : List (Seg P)} {past : List Nat}
    {i j seed : Nat}
    (hseed : firstSeedFrom xs i = some seed)
    (hle : seed ≤ i + 1)
    (hord : carryScore CarryNineParams.default xs past i j = some 0) :
    3 ≤ j - i ∧ j - i ≤ 10 ∧
      (j - i = 10 → seed = i + 1 ∧ j = seed + 9 ∧
        (Center.window? xs seed (seed + 9)).isSome = true) := by
  have hge := (firstSeedFrom_props hseed).1
  have hcls := (carryScore_eq_zero_iff CarryNineParams.default xs past i j).mp hord
  unfold carryClass at hcls
  rw [carrySeed?_default_eq, hseed] at hcls
  simp only [Bind.bind, Option.bind] at hcls
  split at hcls
  · cases hcls
  · rename_i hrange
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrange
    split at hcls
    · rename_i hcap
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
      split at hcls
      · cases hcls
      · rename_i hjcap
        have hjEq : j = seed + 9 := by simpa using hjcap
        refine ⟨by omega, by omega, fun _ => ⟨by omega, hjEq, hcap.2⟩⟩
    · split at hcls
      · cases hcls
      · split at hcls
        · cases hcls
        · rename_i hltCap
          simp only [not_le] at hltCap
          exact ⟨by omega, by omega, fun h10 => by omega⟩

/-- **猜想 1 普通块紧上界（`Zigzag`）**：
在 `Zigzag` 上，因共端九段窗口必升级（`zigzag_nineAt_of_window_nine`），普通块永不触及九段封顶，
故任意普通块（`carryScore = some 0`）均满足 **`3 ≤ j - i ∧ j - i ≤ 9`**！ -/
theorem zigzag_ordinary_block_length_le_nine (zz : Zigzag P) {past : List Nat} {i j : Nat}
    (hord : carryScore CarryNineParams.default zz.toAltSeq.items past i j = some 0) :
    3 ≤ j - i ∧ j - i ≤ 9 := by
  have hcls := (carryScore_eq_zero_iff CarryNineParams.default zz.toAltSeq.items past i j).mp hord
  unfold carryClass at hcls
  rw [carrySeed?_default_eq] at hcls
  cases hseed : firstSeedFrom zz.toAltSeq.items i with
  | none => simp [hseed] at hcls
  | some seed =>
    have hge := (firstSeedFrom_props hseed).1
    have hle : seed ≤ i + 1 := by
      rcases zigzag_firstSeedFrom_le_succ zz hseed with rfl | rfl <;> omega
    rw [hseed] at hcls
    simp only [Bind.bind, Option.bind] at hcls
    split at hcls
    · cases hcls
    · rename_i hrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrange
      split at hcls
      · rename_i hcap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
        split at hcls
        · cases hcls
        · rename_i hjcap
          have hjEq : j = seed + 9 := by simpa using hjcap
          cases hw9 : Center.window? zz.toAltSeq.items seed (seed + 9) with
          | none => simp [hw9] at hcap
          | some z9 =>
            have hnine := zigzag_nineAt_of_window_nine zz hw9
            have hne : nineEnd? CarryNineParams.default zz.toAltSeq.items seed = some j := by
              simp [nineEnd?, hnine, hjEq]
            simp [hne] at hcls
      · split at hcls
        · cases hcls
        · split at hcls
          · cases hcls
          · rename_i hltCap
            simp only [not_le] at hltCap
            omega

/-- **猜想 1 普通块主定理（含原陈述与更紧上界 9，任意层深与历史下的唯一占优块尾）**： -/
theorem zigzag_winner_ordinary_length_bounds (zz : Zigzag P) {k i j : Nat} {past : List Nat}
    (_hwin : winners (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i = [j])
    (hord : carryScore CarryNineParams.default zz.toAltSeq.items past i j = some 0) :
    3 ≤ j - i ∧ j - i ≤ 9 ∧ j - i ≤ 10 ∧
      (j - i = 10 → firstSeedFrom zz.toAltSeq.items i = some (i + 1) ∧ j = i + 10 ∧
        (Center.window? zz.toAltSeq.items (i + 1) (i + 10)).isSome = true) := by
  obtain ⟨hlo, hhi⟩ := zigzag_ordinary_block_length_le_nine zz hord
  exact ⟨hlo, hhi, by omega, fun h10 => by omega⟩

/-- 辅助引理：`Center.window? (xs.take j) s t = some z` 蕴含 `Center.window? xs s t = some z`。 -/
theorem window?_of_take {xs : List (Seg P)} {j s t : Nat} {z : Center P}
    (hw : Center.window? (xs.take j) s t = some z) :
    Center.window? xs s t = some z := by
  have hle_take := (window?_info hw).2.2.2.1
  have hle_j : t ≤ j := by
    rw [List.length_take] at hle_take; omega
  have hle_xs : t ≤ xs.length := by
    rw [List.length_take] at hle_take; omega
  have hext : (xs.take j).extract s t = xs.extract s t := by
    rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro idx hi1 hi2
      simp only [List.length_take, List.length_drop] at hi1 hi2
      simp [List.getElem_take, List.getElem_drop]
  unfold Center.window? at hw ⊢
  have hn1 : ¬ (t > (xs.take j).length) := by omega
  have hn2 : ¬ (t > xs.length) := by omega
  simp only [hn1, ↓reduceIte] at hw
  simp only [hn2, ↓reduceIte, ← hext]
  exact hw

/-- **猜想 1 升级块紧上界 `L = 19` 主定理（`Zigzag`，评分 1 或 2 均适用）**：
在 `Zigzag` 上，任意起点 `i`、既往切点表 `past` 下，若 `carryClass = some 1`
（等价于 `carryScore = some 1 ∨ carryScore = some 2`），则必有 **`3 ≤ j - i ∧ j - i ≤ 19`**。 -/
theorem zigzag_upgrade_block_length_le_19 (zz : Zigzag P) {past : List Nat} {i j : Nat}
    (hup : carryClass CarryNineParams.default zz.toAltSeq.items past i j = some 1) :
    3 ≤ j - i ∧ j - i ≤ 19 := by
  unfold carryClass at hup
  rw [carrySeed?_default_eq] at hup
  cases hseed : firstSeedFrom zz.toAltSeq.items i with
  | none => simp [hseed] at hup
  | some seed =>
    have hge := (firstSeedFrom_props hseed).1
    have hseed_le : seed ≤ i + 1 := by
      rcases zigzag_firstSeedFrom_le_succ zz hseed with rfl | rfl <;> omega
    rw [hseed] at hup
    simp only [Bind.bind, Option.bind] at hup
    split at hup
    · cases hup
    · rename_i hrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrange
      split at hup
      · split at hup
        · cases hup
        · rename_i hjcap
          have hjEq : j = seed + 9 := by simpa using hjcap
          omega
      · rename_i hnotcap
        split at hup
        · rename_i hpb
          simp only [Bool.and_eq_true] at hpb
          have hetp := hpb.1
          unfold earlyTimingPullback at hetp
          rw [List.any_eq_true] at hetp
          obtain ⟨extra, hex_mem, hex_true⟩ := hetp
          rw [List.mem_range] at hex_mem
          let zzj := zigzagTake zz j
          have hitems : zzj.toAltSeq.items = zz.toAltSeq.items.take j := rfl
          cases hwz : Center.window? (zz.toAltSeq.items.take j) seed (seed + 3 + extra) with
          | none => simp [hwz] at hex_true
          | some z =>
            simp only [hwz] at hex_true
            have hex_le5 : extra ≤ 5 := by
              by_contra h6
              have heq6 : extra = 6 := by omega
              subst heq6
              have hw9_xs : Center.window? zz.toAltSeq.items seed (seed + 9) = some z := by
                have := window?_of_take hwz
                simpa [show seed + 3 + 6 = seed + 9 by omega] using this
              have hj9 : seed + 9 ≤ j := by
                have hlt := (window?_info hwz).2.2.2.1
                rw [List.length_take] at hlt; omega
              have hcap_true : (decide (seed + 9 ≤ j) &&
                  (Center.window? zz.toAltSeq.items seed (seed + 9)).isSome) = true := by
                simp [hj9, hw9_xs]
              exact hnotcap hcap_true
            cases hdep : (z.departureIndex? .up (zz.toAltSeq.items.take j) <|>
                z.departureIndex? .down (zz.toAltSeq.items.take j)) with
            | none => simp [hdep] at hex_true
            | some k =>
              simp only [hdep, Option.bind_some] at hex_true
              have hk_eq : k = z.stop - 1 := by
                have hdep_one : z.departureIndex? .up zzj.toAltSeq.items = some k ∨
                    z.departureIndex? .down zzj.toAltSeq.items = some k := by
                  rw [hitems]
                  cases hu : z.departureIndex? .up (zz.toAltSeq.items.take j) with
                  | some k' =>
                    simp [hu] at hdep
                    exact Or.inl (by rw [hdep])
                  | none =>
                    simp [hu] at hdep
                    exact Or.inr hdep
                rcases hdep_one with hdu | hdd
                · exact (zigzag_departureIndex?_eq_stop_sub_one zzj (by rw [hitems]; exact hwz) hdu).1
                · exact (zigzag_departureIndex?_eq_stop_sub_one zzj (by rw [hitems]; exact hwz) hdd).1
              have hzstop : z.stop = seed + 3 + extra := (window?_info hwz).2.1
              cases hn : firstSeedFrom (zz.toAltSeq.items.take j) (k + 1) with
              | none => simp [hn] at hex_true
              | some n =>
                simp only [hn, Option.any_some] at hex_true
                have hn_le : n ≤ (k + 1) + 1 := by
                  rcases zigzag_firstSeedFrom_le_succ zzj (by rw [hitems]; exact hn) with rfl | rfl <;>
                    omega
                cases hwn : Center.window? (zz.toAltSeq.items.take j) n j with
                | none => simp [hwn] at hex_true
                | some nxt =>
                  simp only [hwn, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hex_true
                  have hn_stop := (window?_info hwn).2.1
                  have hn_start := (window?_info hwn).1
                  have hcov_len : j - n = nxt.cover.length := by
                    unfold Center.stop at hn_stop; omega
                  have hj_le_n9 : j ≤ n + 9 := by omega
                  omega
        · split at hup
          · cases hup
          · dsimp only [CarryNineParams.default] at hup
            split at hup
            · split at hup <;> cases hup
            · cases hup

/-- **猜想 1 升级块主定理（评分 1 或 2，含唯一占优块尾推论）**： -/
theorem zigzag_winner_upgrade_length_bounds (zz : Zigzag P) {k i j : Nat} {past : List Nat}
    (_hwin : winners (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i = [j])
    (hup : carryScore CarryNineParams.default zz.toAltSeq.items past i j = some 1 ∨
      carryScore CarryNineParams.default zz.toAltSeq.items past i j = some 2) :
    3 ≤ j - i ∧ j - i ≤ 19 :=
  zigzag_upgrade_block_length_le_19 zz ((carryScore_upgrade_iff _ _ _ _ _).mp hup)

end

end ChanLab.Tower
