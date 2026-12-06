import ChanExplore.Leading2487.Defs

/-!
# 票 #2487 核心基础引理：不可能性定理、通用非空性、共端折线成核界与一般缩长存在性

本模块建立四个贯通全篇的一般性定理：
1. **C 读法与 `LawSeeded` 的一般不相容定理** `skip_nonseeded_lead_incompatible_with_LawSeeded`
   及其在 `b10323` 上的推论 `no_LawSeeded_rule_splits_b10323_lead` 与 `anchoredZero_rejects_unanchored_1_4`。
2. **通用非空性充要刻画** `localCanonical_nonempty_iff_ends0`：任意块规则的局部规范塔非空当且仅当第 0 层起点 0 有合法块尾。
3. **共端折线连续无核不可能定理** `zigzag_seed_or_next_seed`：在任意长度至少为 4 的 `Zigzag P` 上，
   相邻两个三段窗口不可能同时不成核，从而 `firstSeedFrom` 至多跳过 1 段（`zigzag_firstSeedFrom_le_succ`）。
4. **一般缩长/有界深度规范塔存在唯一性定理** `localCanonical_exists_unique_of_shrink`，
   为违反 `MinThree` 但依然严格缩长或有深度上限的候选规则（如 C1a、C1b、C1aAll、C1bAll）提供统一存在性证明。
-/

namespace ChanExplore.Leading2487

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section WindowAndSeedHelpers

variable {P : Type u} [LinearOrder P]

/-- `Center.window? xs i (i + 3)` 有值当且仅当 `CanSeedCenter xs i = true`。 -/
theorem window3_isSome_iff_canSeed (xs : List (Seg P)) (i : Nat) :
    (Center.window? xs i (i + 3)).isSome = true ↔ CanSeedCenter xs i = true := by
  constructor
  · exact canSeedCenter_of_window3
  · intro h
    unfold CanSeedCenter at h
    cases h0 : xs[i]? with
    | none => simp [h0] at h
    | some a =>
      cases h1 : xs[i + 1]? with
      | none => simp [h0, h1] at h
      | some b =>
        cases h2 : xs[i + 2]? with
        | none => simp [h0, h1, h2] at h
        | some c =>
          simp only [h0, h1, h2, decide_eq_true_eq] at h
          have hlen : i + 3 ≤ xs.length := by
            by_contra hlt
            have hge : xs.length ≤ i + 2 := by omega
            have hnone : xs[i + 2]? = none := List.getElem?_eq_none hge
            rw [hnone] at h2
            contradiction
          have hex : xs.extract i (i + 3) = [a, b, c] := by
            apply List.ext_getElem
            · simp [List.extract]; omega
            · intro n hn _
              simp [List.extract] at hn
              have hni : i + n < xs.length := by omega
              have hget : (xs.extract i (i + 3))[n]'(by simp [List.extract]; omega) = xs[i + n]'hni := by
                simp only [List.extract, List.getElem_take, List.getElem_drop]
              rw [hget]
              rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
              · have heq := List.getElem?_eq_getElem hni
                exact (by simpa [Nat.add_zero, h0] using heq : a = xs[i]).symm
              · have heq := List.getElem?_eq_getElem hni
                exact (by simpa [h1] using heq : b = xs[i + 1]).symm
              · have heq := List.getElem?_eq_getElem hni
                exact (by simpa [h2] using heq : c = xs[i + 2]).symm
          unfold Center.window?
          simp only [show ¬ (i + 3 > xs.length) by omega, ↓reduceIte, hex]
          rw [dite_eq_left h]
          have hempty : ∀ s ∈ ([] : List (Seg P)),
              overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ : Bar P) s.range := by simp
          rw [dite_eq_left hempty]
          rfl

/-- `firstSeedFrom xs i = none` 当且仅当从 `i` 起的每个位置均不成核。 -/
theorem firstSeedFrom_eq_none_iff (xs : List (Seg P)) (i : Nat) :
    firstSeedFrom xs i = none ↔ ∀ m, i ≤ m → (Center.window? xs m (m + 3)).isSome = false := by
  constructor
  · intro h m hm
    unfold firstSeedFrom at h
    by_cases hlt : m < xs.length
    · have hmem : m ∈ (List.range (xs.length - i)).map (i + ·) :=
        List.mem_map.mpr ⟨m - i, List.mem_range.mpr (by omega), by omega⟩
      exact List.find?_eq_none.mp h m hmem |> Bool.eq_false_iff.mpr
    · cases hw : Center.window? xs m (m + 3) with
      | none => rfl
      | some z =>
        have hb := window?_le_len hw
        omega
  · intro h
    unfold firstSeedFrom
    apply List.find?_eq_none.mpr
    intro m hm
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    rw [h (i + a) (by omega)]
    simp

/-- `firstSeedFrom xs i` 有值当且仅当存在 `m ≥ i` 使得 `CanSeedCenter xs m = true`。 -/
theorem firstSeedFrom_isSome_iff (xs : List (Seg P)) (i : Nat) :
    (firstSeedFrom xs i).isSome = true ↔ ∃ m, i ≤ m ∧ CanSeedCenter xs m = true := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    have hi := firstSeedFrom_info hs
    exact ⟨s, hi.1, (window3_isSome_iff_canSeed xs s).mp hi.2.1⟩
  · rintro ⟨m, hm, hseed⟩
    cases hf : firstSeedFrom xs i with
    | some s => rfl
    | none =>
      have hall := (firstSeedFrom_eq_none_iff xs i).mp hf m hm
      have hw := (window3_isSome_iff_canSeed xs m).mpr hseed
      rw [hw] at hall
      contradiction

/-- `firstSeedFrom xs i = some i` 当且仅当起点 `i` 本身成核。 -/
theorem firstSeedFrom_eq_some_self_iff (xs : List (Seg P)) (i : Nat) :
    firstSeedFrom xs i = some i ↔ (Center.window? xs i (i + 3)).isSome = true := by
  constructor
  · intro h
    exact (firstSeedFrom_info h).2.1
  · intro h
    cases hf : firstSeedFrom xs i with
    | none =>
      have := (firstSeedFrom_eq_none_iff xs i).mp hf i (le_refl i)
      rw [h] at this; contradiction
    | some s =>
      have hi := firstSeedFrom_info hf
      by_cases heq : s = i
      · subst heq; rfl
      · have hlt : i < s := Nat.lt_of_le_of_ne hi.1 (Ne.symm heq)
        have hfalse := hi.2.2 i (le_refl i) hlt
        rw [h] at hfalse; contradiction

/-- `firstSeedFrom` 在前导跳过后的后缀中仍指向同一个首核。 -/
theorem firstSeedFrom_of_between {xs : List (Seg P)} {i k s : Nat}
    (h : firstSeedFrom xs i = some s) (hik : i ≤ k) (hks : k ≤ s) :
    firstSeedFrom xs k = some s := by
  have hi := firstSeedFrom_info h
  cases hf : firstSeedFrom xs k with
  | none =>
    have := (firstSeedFrom_eq_none_iff xs k).mp hf s hks
    rw [hi.2.1] at this; contradiction
  | some s' =>
    have hi' := firstSeedFrom_info hf
    have hle1 : s' ≤ s := by
      by_contra hgt
      have hlt : s < s' := by omega
      have := hi'.2.2 s hks hlt
      rw [hi.2.1] at this; contradiction
    have hle2 : s ≤ s' := by
      by_contra hgt
      have hlt : s' < s := by omega
      have := hi.2.2 s' (by omega) hlt
      rw [hi'.2.1] at this; contradiction
    have : s' = s := by omega
    subst this; rfl

end WindowAndSeedHelpers

section ImpossibilityForC

variable {P : Type u} [LinearOrder P]

/-- **一般不可能性定理（C 读法与 `LawSeeded` 不相容）**：
对任意满足 `LawSeeded` 的块规则 `r`、任意段列 `xs`、任意 `i < s`，
只要 `[i, s)` 内不存在任何可成核三段窗口（例如 `firstSeedFrom xs i = some s` 且 `i < s`），
则对任意 `j` 满足 `i < j ≤ s`，`r.rank k xs past i j = none`。
换言之，满足 `LawSeeded` 的块规则不可能把不成核前导段 `[i, s)` 或其任何真前缀记为独立合法块。 -/
theorem skip_nonseeded_lead_incompatible_with_LawSeeded
    (r : BlockRule.{u}) (hseed : LawSeeded r)
    (k : Nat) (xs : List (Seg P)) (past : List Nat) {i s j : Nat}
    (hno : ∀ n, i ≤ n → n + 3 ≤ s → CanSeedCenter xs n = false)
    (hjs : j ≤ s) :
    r.rank k xs past i j = none := by
  cases hr : r.rank k xs past i j with
  | none => rfl
  | some sc =>
    exfalso
    have ⟨h3, hany⟩ := hseed k xs past i j (by simp [hr])
    obtain ⟨n, hn, hcan⟩ := List.any_eq_true.mp hany
    have hn' := List.mem_range.mp hn
    have hf := hno (i + n) (by omega) (by omega)
    rw [hcan] at hf
    contradiction

/-- 特化到 `firstSeedFrom xs i = some s`：满足 `LawSeeded` 的规则在 `j ≤ s` 处恒返回 `none`。 -/
theorem skip_lead_before_firstSeed_none
    (r : BlockRule.{u}) (hseed : LawSeeded r)
    (k : Nat) (xs : List (Seg P)) (past : List Nat) {i s j : Nat}
    (hf : firstSeedFrom xs i = some s) (hjs : j ≤ s) :
    r.rank k xs past i j = none := by
  apply skip_nonseeded_lead_incompatible_with_LawSeeded r hseed k xs past (s := s) _ hjs
  intro n hn1 hn2
  have hi := firstSeedFrom_info hf
  have hw := hi.2.2 n hn1 (by omega)
  cases hc : CanSeedCenter xs n with
  | false => rfl
  | true =>
    have h1 := (window3_isSome_iff_canSeed xs n).mpr hc
    rw [h1] at hw; contradiction

/-- 在 `b10323` 上，不存在任何满足 `LawSeeded` 的块规则能产出第 0 层切点行为 `[0, 1, 4]` 的合法塔。 -/
theorem no_LawSeeded_rule_splits_b10323_lead
    (r : BlockRule.{0}) (hseed : LawSeeded r) (dir : CoarseDirPolicy)
    (t : LevelTower r dir b10323.val)
    (hvalid : ValidDecomp t = true)
    (hrow0 : t.cuts[0]? = some [0, 1, 4]) : False := by
  have hst : t.stages? ≠ none := by
    unfold ValidDecomp at hvalid
    cases he : t.stages? with
    | none => simp [he] at hvalid
    | some _ => simp
  obtain ⟨⟨lv, top⟩, hreal⟩ := Option.ne_none_iff_exists'.mp hst
  cases hcuts : t.cuts with
  | nil => simp [hcuts] at hrow0
  | cons row rows =>
    rw [hcuts] at hrow0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hrow0
    subst row
    unfold LevelTower.stages? at hreal
    rw [hcuts] at hreal
    unfold realize at hreal
    cases hasc : (Stage.bottom b10323.val).ascend dir [0, 1, 4] with
    | none => simp [hasc] at hreal
    | some pair =>
      obtain ⟨lc, up⟩ := pair
      cases hrest : realize dir up rows with
      | none => simp [hasc, hrest] at hreal
      | some restPair =>
        obtain ⟨lv', top'⟩ := restPair
        simp [hasc, hrest] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hlc : lc = [0, 1, 4] := by
          cases dir
          have : (Stage.bottom b10323.val).ascend .firstSegment [0, 1, 4] = some (lc, up) := hasc
          have hcomp : ((Stage.bottom b10323.val).ascend .firstSegment [0, 1, 4]).map Prod.fst =
              some [0, 1, 4] := by decide +kernel
          rw [this] at hcomp
          exact Option.some.inj hcomp
        subst hlc
        unfold ValidDecomp at hvalid
        have hst' : t.stages? = some ((Stage.bottom b10323.val, [0, 1, 4]) :: lv', top') := by
          unfold LevelTower.stages?
          rw [hcuts]
          simp [realize, hasc, hrest]
        rw [hst'] at hvalid
        simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff] at hvalid
        have hblk := hvalid.1
        simp only [List.tail_cons, List.zip_cons_cons, List.zipIdx_cons, List.all_cons,
          Bool.and_eq_true_iff] at hblk
        have h01 : (r.rank 0 b10323.val.items [] 0 1).isSome = true := hblk.1
        have hnone : r.rank 0 b10323.val.items [] 0 1 = none :=
          skip_lead_before_firstSeed_none r hseed 0 b10323.val.items []
            (show firstSeedFrom b10323.val.items 0 = some 1 by decide +kernel) (le_refl 1)
        rw [hnone] at h01
        simp at h01

/-- 推论：不存在任何满足五项 `InterfaceLaws` 的块规则在 `b10323` 上产出第 0 层切点行为 `[0, 1, 4]` 的合法塔。 -/
theorem no_InterfaceLaws_rule_splits_b10323_lead
    (r : BlockRule.{0}) (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (t : LevelTower r dir b10323.val)
    (hvalid : ValidDecomp t = true)
    (hrow0 : t.cuts[0]? = some [0, 1, 4]) : False := by
  have hseed : LawSeeded r := by
    intro A _ k xs past i j hr
    have hw := hlaws k xs xs (⟨id, fun _ _ => Iff.rfl⟩ : OrderEmb A A) past i j
    simp only [checkStageInterfaceLaws, Bool.and_eq_true_iff] at hw
    have hs := hw.1.1.1.2
    simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs
  exact no_LawSeeded_rule_splits_b10323_lead r hseed dir t hvalid hrow0

/-- 现行 `LevelTower` 的 `anchoredZero` 约束直接排除 `[1, 4]` 作为切点行。 -/
theorem anchoredZero_rejects_unanchored_1_4
    (r : BlockRule.{0}) (dir : CoarseDirPolicy)
    (t : LevelTower r dir b10323.val) :
    ∀ row ∈ t.cuts, row ≠ [1, 4] := by
  intro row hmem heq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
  have h0 : c.marks.head? = some 0 := t.anchored c hc
  rw [heq] at h0
  simp at h0

end ImpossibilityForC

section GeneralNonempty

variable {P : Type u} [LinearOrder P]

/-- **通用非空性充要定理**：对任意规则 `r` 与其局部规范分解 `t`，
规范塔非空（`t.val.cuts ≠ []`）当且仅当第 0 层起点 0 存在合法块尾（`r.ends 0 base.items [] 0 ≠ []`）。 -/
theorem localCanonical_nonempty_iff_ends0 {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {base : AltSeq P} (t : LocalCanonicalDecomp r dir base) :
    t.val.cuts ≠ [] ↔ r.ends 0 base.items [] 0 ≠ [] := by
  have hrun : Run r dir 0 (Stage.bottom base) t.val.cuts :=
    run_of_localCanonical t.val t.property.2
  constructor
  · intro hne
    cases hcuts : t.val.cuts with
    | nil => exact False.elim (hne hcuts)
    | cons row tail =>
      rw [hcuts] at hrun
      cases hrun with
      | next hs hc _ => exact initial_nonempty r 0 hs hc
  · intro hends hnil
    rw [hnil] at hrun
    cases hrun with
    | top he => exact hends he

end GeneralNonempty

section ZigzagSeedBound

variable {P : Type u} [LinearOrder P]

private theorem zigzag_get_joined (z : Zigzag P) {i : Nat} (hi : i + 1 < z.val.items.length) :
    (z.val.items[i]'(by omega)).zigEnd = (z.val.items[i + 1]'hi).zigStart := by
  have hmem : (z.val.items[i]'(by omega), z.val.items[i + 1]'hi) ∈
      z.val.items.zip z.val.items.tail := by
    have hlen : (z.val.items.zip z.val.items.tail).length = z.val.items.length - 1 := by
      simp
    have hidx : i < (z.val.items.zip z.val.items.tail).length := by omega
    have hget : (z.val.items.zip z.val.items.tail)[i]'hidx =
        (z.val.items[i]'(by omega), z.val.items[i + 1]'hi) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [← hget]
    exact List.getElem_mem hidx
  exact z.property _ hmem

private theorem zigzag_get_alt (z : Zigzag P) {i : Nat} (hi : i + 1 < z.val.items.length) :
    (z.val.items[i]'(by omega)).dir ≠ (z.val.items[i + 1]'hi).dir := by
  have hchain := List.isChain_iff_getElem.mp z.val.alternating
  exact hchain i (by omega)

/-- **共端折线连续无核不可能定理**：
在任意共端交替折线 `z : Zigzag P` 上，只要 `i + 4 ≤ z.val.items.length`，
则 `[i, i + 3)` 与 `[i + 1, i + 4)` 中至少有一个成核。 -/
theorem zigzag_seed_or_next_seed (z : Zigzag P) {i : Nat} (hi : i + 4 ≤ z.val.items.length) :
    CanSeedCenter z.val.items i = true ∨ CanSeedCenter z.val.items (i + 1) = true := by
  let s0 := z.val.items[i]'(by omega)
  let s1 := z.val.items[i + 1]'(by omega)
  let s2 := z.val.items[i + 2]'(by omega)
  let s3 := z.val.items[i + 3]'(by omega)
  have h01_d : s0.dir ≠ s1.dir := zigzag_get_alt z (by omega)
  have h12_d : s1.dir ≠ s2.dir := zigzag_get_alt z (by omega)
  have h23_d : s2.dir ≠ s3.dir := zigzag_get_alt z (by omega)
  have h01_j : s0.zigEnd = s1.zigStart := zigzag_get_joined z (by omega)
  have h12_j : s1.zigEnd = s2.zigStart := zigzag_get_joined z (by omega)
  have h23_j : s2.zigEnd = s3.zigStart := zigzag_get_joined z (by omega)
  have hc0 : CanSeedCenter z.val.items i = decide ((seedBounds s0 s1 s2).1 ≤ (seedBounds s0 s1 s2).2) := by
    unfold CanSeedCenter
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega)]
  have hc1 : CanSeedCenter z.val.items (i + 1) = decide ((seedBounds s1 s2 s3).1 ≤ (seedBounds s1 s2 s3).2) := by
    unfold CanSeedCenter
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega)]
  by_cases hseed0 : (seedBounds s0 s1 s2).1 ≤ (seedBounds s0 s1 s2).2
  · left; exact hc0.trans (decide_eq_true hseed0)
  · right
    rw [hc1, decide_eq_true_eq]
    unfold seedBounds at hseed0 ⊢
    dsimp only at hseed0 ⊢
    cases hd0 : s0.dir <;> cases hd1 : s1.dir <;> cases hd2 : s2.dir <;> cases hd3 : s3.dir
    all_goals
      try (rw [hd0, hd1] at h01_d; exact False.elim (h01_d rfl))
      try (rw [hd1, hd2] at h12_d; exact False.elim (h12_d rfl))
      try (rw [hd2, hd3] at h23_d; exact False.elim (h23_d rfl))
    · -- up, down, up, down: s0.hi = s1.hi, s1.lo = s2.lo, s2.hi = s3.hi
      simp only [Seg.zigStart, Seg.zigEnd, hd0, hd1, hd2, hd3] at h01_j h12_j h23_j
      have hord0 := s0.range.ordered
      have hord1 := s1.range.ordered
      have hord2 := s2.range.ordered
      have hord3 := s3.range.ordered
      have hlt : min (min s0.range.hi s1.range.hi) s2.range.hi <
          max (max s0.range.lo s1.range.lo) s2.range.lo := lt_of_not_ge hseed0
      -- 由 s0.hi = s1.hi 且 s1.lo = s2.lo，s2.hi < s0.lo 推出 s2.hi ≤ s1.hi 与 s1.lo ≤ s2.hi
      have h2hi_lt : s2.range.hi < s0.range.lo := by
        have hmin : min (min s0.range.hi s1.range.hi) s2.range.hi = min s0.range.hi s2.range.hi := by
          rw [h01_j, min_self]
        have hmax : max (max s0.range.lo s1.range.lo) s2.range.lo = max s0.range.lo s1.range.lo := by
          rw [h12_j, max_assoc, max_self]
        rw [hmin, hmax] at hlt
        rcases lt_max_iff.mp hlt with h | h
        · rcases min_lt_iff.mp h with h1 | h2
          · exact False.elim (not_lt_of_ge hord0 h1)
          · exact h2
        · rcases min_lt_iff.mp h with h1 | h2
          · rw [h01_j] at h1; exact False.elim (not_lt_of_ge hord1 h1)
          · rw [h12_j] at h2; exact False.elim (not_lt_of_ge hord2 h2)
      -- 证明 s2.hi 是 s1, s2, s3 的公共点：max(s1.lo, s2.lo, s3.lo) ≤ s2.hi ≤ min(s1.hi, s2.hi, s3.hi)
      have hle_left : max (max s1.range.lo s2.range.lo) s3.range.lo ≤ s2.range.hi := by
        apply max_le
        · apply max_le
          · rw [h12_j]; exact hord2
          · exact hord2
        · rw [h23_j]; exact hord3
      have hle_right : s2.range.hi ≤ min (min s1.range.hi s2.range.hi) s3.range.hi := by
        apply le_min
        · apply le_min
          · rw [← h01_j]; exact le_trans (le_of_lt h2hi_lt) hord0
          · exact le_refl _
        · rw [h23_j]
      exact le_trans hle_left hle_right
    · -- down, up, down, up: s0.lo = s1.lo, s1.hi = s2.hi, s2.lo = s3.lo
      simp only [Seg.zigStart, Seg.zigEnd, hd0, hd1, hd2, hd3] at h01_j h12_j h23_j
      have hord0 := s0.range.ordered
      have hord1 := s1.range.ordered
      have hord2 := s2.range.ordered
      have hord3 := s3.range.ordered
      have hlt : min (min s0.range.hi s1.range.hi) s2.range.hi <
          max (max s0.range.lo s1.range.lo) s2.range.lo := lt_of_not_ge hseed0
      have h0hi_lt : s0.range.hi < s2.range.lo := by
        have hmin : min (min s0.range.hi s1.range.hi) s2.range.hi = min s0.range.hi s1.range.hi := by
          rw [h12_j, min_assoc, min_self]
        have hmax : max (max s0.range.lo s1.range.lo) s2.range.lo = max s0.range.lo s2.range.lo := by
          rw [h01_j, max_self]
        rw [hmin, hmax] at hlt
        rcases lt_max_iff.mp hlt with h | h
        · rcases min_lt_iff.mp h with h1 | h2
          · exact False.elim (not_lt_of_ge hord0 h1)
          · rw [h01_j] at h2; exact False.elim (not_lt_of_ge hord1 h2)
        · rcases min_lt_iff.mp h with h1 | h2
          · exact h1
          · rw [h12_j] at h2; exact False.elim (not_lt_of_ge hord2 h2)
      -- 证明 s2.lo 是 s1, s2, s3 的公共点：max(s1.lo, s2.lo, s3.lo) ≤ s2.lo ≤ min(s1.hi, s2.hi, s3.hi)
      have hle_left : max (max s1.range.lo s2.range.lo) s3.range.lo ≤ s2.range.lo := by
        apply max_le
        · apply max_le
          · rw [← h01_j]; exact le_trans hord0 (le_of_lt h0hi_lt)
          · exact le_refl _
        · rw [h23_j]
      have hle_right : s2.range.lo ≤ min (min s1.range.hi s2.range.hi) s3.range.hi := by
        apply le_min
        · apply le_min
          · rw [h12_j]; exact hord2
          · exact hord2
        · rw [h23_j]; exact hord3
      exact le_trans hle_left hle_right

/-- 推论：在共端折线 `Zigzag P` 上，`firstSeedFrom` 若找到首核 `s`，则前导段至多 1 段（`s = i ∨ s = i + 1`）。 -/
theorem zigzag_firstSeedFrom_le_succ (z : Zigzag P) {i s : Nat}
    (h : firstSeedFrom z.val.items i = some s) : s = i ∨ s = i + 1 := by
  have hi := firstSeedFrom_info h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi.2.1
  have hlen := (window?_le_len hc).2
  by_cases hgt : i + 2 ≤ s
  · exfalso
    have h4 : i + 4 ≤ z.val.items.length := by omega
    rcases zigzag_seed_or_next_seed z h4 with h0 | h1
    · have hf0 := hi.2.2 i (le_refl i) (by omega)
      rw [(window3_isSome_iff_canSeed z.val.items i).mpr h0] at hf0
      contradiction
    · have hf1 := hi.2.2 (i + 1) (by omega) (by omega)
      rw [(window3_isSome_iff_canSeed z.val.items (i + 1)).mpr h1] at hf1
      contradiction
  · omega

/-- 推论：在共端折线 `Zigzag P` 上，`(firstSeedFrom z.val.items 0).isSome = true`
当且仅当段数至少 4，或者段数恰好 3 且起点 0 成核。 -/
theorem zigzag_firstSeedFrom_isSome_iff (z : Zigzag P) :
    (firstSeedFrom z.val.items 0).isSome = true ↔
      4 ≤ z.val.items.length ∨ (z.val.items.length = 3 ∧ CanSeedCenter z.val.items 0 = true) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    have hi := firstSeedFrom_info hs
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hc).2
    by_cases h4 : 4 ≤ z.val.items.length
    · exact Or.inl h4
    · right
      have hs0 : s = 0 := by omega
      subst hs0
      exact ⟨by omega, (window3_isSome_iff_canSeed z.val.items 0).mp hi.2.1⟩
  · intro h
    apply (firstSeedFrom_isSome_iff z.val.items 0).mpr
    rcases h with h4 | ⟨_, hseed⟩
    · rcases zigzag_seed_or_next_seed z h4 with h0 | h1
      · exact ⟨0, le_refl 0, h0⟩
      · exact ⟨1, by omega, h1⟩
    · exact ⟨0, le_refl 0, hseed⟩

end ZigzagSeedBound

section GeneralShrinkExistence

variable {P : Type u} [LinearOrder P]

/-- 一般缩长构造：若某规则满足 `DeterministicRule`，且每次非空行走要么使上层段数严格变小，
要么下一层直接无合法块尾，则对任意 `AltSeq P` 存在切点唯一的局部规范塔。 -/
private theorem construct_localCanonical_of_shrink {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {n : Nat} (s : Stage P) (k : Nat) (g : Good n s)
    (hd : DeterministicRule r)
    (hshrink : ∀ (k : Nat) (xs : List (Seg P)) (j : Nat) (js : List Nat),
      Walk r k xs [] 0 (j :: js) →
        (j :: js).length < xs.length ∨ ∀ ys : List (Seg P), r.ends (k + 1) ys [] 0 = []) :
    ∃ (rows : List (CutChain n)) (lv : List (Stage P × List Nat)) (top : Stage P),
      Fit s.raw rows ∧ realize dir s (rows.map CutChain.marks) = some (lv, top) ∧
      (lv.zipIdx k).all (okR r) = true ∧ (lv.zipIdx k).all (okV r) = true ∧
      r.ends (k + lv.length) top.items [] 0 = [] := by
  obtain ⟨tail, w⟩ := walk_exists r k s.items hd [] 0
  cases tail with
  | nil =>
    cases w with
    | stop he => exact ⟨[], [], s, .nil, rfl, rfl, rfl, he⟩
  | cons j js =>
    obtain ⟨row, up, anch, sub, asc, good, raw, len⟩ := lift_row r k dir g w
    have chk := blocks_of_walk r k s.items w
    rcases hshrink k s.items j js w with hsmall | hstop
    · have smaller : up.items.length < s.items.length := by
        rw [len]; exact hsmall
      obtain ⟨rows, lv, top, fit, real, det, valid, done⟩ :=
        construct_localCanonical_of_shrink (dir := dir) up (k + 1) good hd hshrink
      refine ⟨row :: rows, (s, 0 :: j :: js) :: lv, top, .cons anch sub (raw ▸ fit), ?_, ?_, ?_, ?_⟩
      · simp [realize, asc, real]
      · exact Bool.and_eq_true_iff.mpr ⟨chk, det⟩
      · exact Bool.and_eq_true_iff.mpr ⟨rank_valid r k s.items chk, valid⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using done
    · refine ⟨[row], [(s, 0 :: j :: js)], up, .cons anch sub (raw ▸ .nil), ?_, ?_, ?_, ?_⟩
      · simp [realize, asc]
      · exact Bool.and_eq_true_iff.mpr ⟨chk, rfl⟩
      · exact Bool.and_eq_true_iff.mpr ⟨rank_valid r k s.items chk, rfl⟩
      · simpa using hstop up.items
termination_by s.items.length

/-- 一般缩长/停层规范塔存在唯一定理。 -/
theorem localCanonical_exists_unique_of_shrink {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {base : AltSeq P}
    (hd : DeterministicRule r)
    (hshrink : ∀ (k : Nat) (xs : List (Seg P)) (j : Nat) (js : List Nat),
      Walk r k xs [] 0 (j :: js) →
        (j :: js).length < xs.length ∨ ∀ ys : List (Seg P), r.ends (k + 1) ys [] 0 = []) :
    LocalCanonicalUnique r dir base := by
  have gb : Good base.items.length (Stage.bottom base) := by
    constructor <;> simp [Stage.bottom, List.pairwise_lt_range]; omega
  obtain ⟨rows, lv, top, fit, he, det, valid, htop⟩ :=
    construct_localCanonical_of_shrink (dir := dir) (Stage.bottom base) 0 gb hd hshrink
  let t : LevelTower r dir base := ⟨⟨rows, fit.nest⟩, fit.anch, by simp [he]⟩
  have st : t.stages? = some (lv, top) := he
  have vt : ValidDecomp t = true := by simpa [ValidDecomp, st] using valid
  have ct : IsLocalCanonical t = true := by
    simp only [IsLocalCanonical, st, Bool.and_eq_true_iff]
    exact ⟨det, by simpa using htop⟩
  exact ⟨⟨t, vt, ct⟩, fun b => sameCuts_of_localCanonical _ _ ct b.property.2⟩

end GeneralShrinkExistence

end ChanExplore.Leading2487
