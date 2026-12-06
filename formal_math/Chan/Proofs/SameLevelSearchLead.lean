module

public import Chan.Defs.Level.SameLevelSearchLead
public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.CleanSplitRelations

/-!
# 带前导搜索的同级别分解规则的结构性质、一致域与前导长度界

本模块针对 `Chan.Defs.Level.sameLevelSearchLeadRule`（与 `Chan.Defs.Level.sameLevelRule` 并列，
两者不互为替代，亦不设为默认规则），在任意宇宙层 `u` 与任意线性序价格载体 `P : Type u` 上建立：
1. 结构性质：规则级确定性 `Chan.Defs.Level.DeterministicRule`、三段下界
   `Chan.Proofs.CanonicalTower.MinThree`、五项接口律的分律与合取
   `Chan.Defs.Level.InterfaceLaws`（目标深度 `0` 版本不依赖委托子规则；一般目标深度 `d`
   版本以委托子规则满足相应前提为条件），以及目标深度 `0` 下的延伸界
   `Chan.Defs.Level.CarryBoundedProp`（界为 `3`）；
2. 规范塔存在且切点唯一 `Chan.Proofs.CanonicalTower.LocalCanonicalUnique` 与
   `Chan.Defs.Limits.CanonicalUniqueSpec`（目标深度 `0` 无子规则前提；一般目标深度 `d`
   以委托子规则满足确定性与三段下界为充分条件）；
3. 目标深度 `0` 下规范塔非空的充要条件：`t.val.cuts ≠ []` 当且仅当
   `(Chan.Defs.Level.firstSeedFrom base.items 0).isSome = true`；
4. 与 `Chan.Defs.Level.sameLevelRule` 的一致域：定义停下位置
   `Chan.Proofs.SameLevelSearchLead.sameLevelStop`，给出其与 `sameLevelRule 0 sub`
   规范塔行的精确对应关系，并证明目标深度 `0` 下两规则的规范塔切点表相等当且仅当
   从 `sameLevelStop base.items` 起再找不到核；段数不超过 `3` 时相等；一般深度 `d`
   下委托同一子规则时前 `d` 层切点表相同；
5. 共端交替折线 `Chan.Defs.Alt.Zigzag` 上的前导长度界：余量至少 `4` 段时首二三段窗必有其一成核
   （`Chan.Proofs.SameLevelSearchLead.zigzag_seed_or_next_seed`），从 `i` 处找到首核 `s`
   则 `s = i` 或 `s = i + 1`（`Chan.Proofs.SameLevelSearchLead.zigzag_firstSeedFrom_le_succ`），
   以及相应的目标深度 `0` 规范塔非空充要刻画；
6. 与 `Chan.Defs.Level.cleanSplitRule` 的首块关系：在 `Chan.Defs.Level.evalCleanSplitState`
   为 `.fresh` 且 `Chan.Defs.Level.cleanNineAt` 成立时，两者的首块右端均为 `s + 3`。
-/

@[expose] public section

namespace Chan.Proofs.SameLevelSearchLead

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit

universe u

section Helpers

variable {P : Type u} [LinearOrder P]

private theorem any_canSeed_of_pos {xs : List (Seg P)} {i s j : Nat}
    (his : i ≤ s) (hsj : s + 3 ≤ j) (hcan : CanSeedCenter xs s = true) :
    (List.range (j - i - 2)).any (fun n => CanSeedCenter xs (i + n)) = true := by
  apply List.any_eq_true.mpr
  refine ⟨s - i, List.mem_range.mpr (by omega), ?_⟩
  have heq : i + (s - i) = s := by omega
  rw [heq]
  exact hcan

private theorem window3_isSome_iff_canSeed (xs : List (Seg P)) (i : Nat) :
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

private theorem firstSeedFrom_eq_none_iff (xs : List (Seg P)) (i : Nat) :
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
        have := (window?_le_len hw).2
        omega
  · intro h
    unfold firstSeedFrom
    apply List.find?_eq_none.mpr
    intro m hm
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    have := h (i + k) (Nat.le_add_right i k)
    simp [this]

private theorem firstSeedFrom_isSome_iff_exists_canSeed (xs : List (Seg P)) (i : Nat) :
    (firstSeedFrom xs i).isSome = true ↔ ∃ m, i ≤ m ∧ CanSeedCenter xs m = true := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    have hi := firstSeedFrom_info hs
    exact ⟨s, hi.1, canSeedCenter_of_window3 hi.2.1⟩
  · rintro ⟨m, hm, hcan⟩
    cases hf : firstSeedFrom xs i with
    | some _ => rfl
    | none =>
      have hnone := (firstSeedFrom_eq_none_iff xs i).mp hf m hm
      have hw := (window3_isSome_iff_canSeed xs m).mpr hcan
      rw [hw] at hnone
      contradiction

private theorem firstSeedFrom_eq_some_self_iff (xs : List (Seg P)) (i : Nat) :
    firstSeedFrom xs i = some i ↔ (Center.window? xs i (i + 3)).isSome = true := by
  constructor
  · intro h
    exact (firstSeedFrom_info h).2.1
  · intro h
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
    have hlen := (window?_le_len hz).2
    obtain ⟨k, hk⟩ : ∃ k, xs.length - i = k + 1 := ⟨xs.length - i - 1, by omega⟩
    unfold firstSeedFrom
    rw [hk, List.range_eq_range', List.range'_succ, List.map_cons, List.find?_cons]
    simp [h]

private theorem ends_eq_nil_of_all_none (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) (h : ∀ j, r.rank k xs past i j = none) :
    r.ends k xs past i = [] := by
  cases he : r.ends k xs past i with
  | nil => rfl
  | cons p ps =>
    have hm : p ∈ r.ends k xs past i := by rw [he]; exact List.mem_cons_self
    obtain ⟨_, _, hr⟩ := mem_ends r k xs hm
    rw [h p.1] at hr
    contradiction

private theorem searchLead_ge_det {A : Type u} [LinearOrder A]
    (d : Nat) (sub : BlockRule.{u}) {k : Nat} (hk : ¬ k < d)
    (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    (sameLevelSearchLeadRule d sub).ends k xs past i ≠ [] →
      (((sameLevelSearchLeadRule d sub).ends k xs past i).filter
        (fun e => (sameLevelSearchLeadRule d sub).preferred k xs past i e.1)).length = 1 := by
  apply det_at
  intro j l hj hl
  obtain ⟨_, hrj, _⟩ := pref_info _ hj
  obtain ⟨_, hrl, _⟩ := pref_info _ hl
  simp only [sameLevelSearchLeadRule, hk, ↓reduceIte] at hrj hrl
  split at hrj
  · split at hrl
    · cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hrj
      | some s =>
        simp only [hf] at hrj hrl
        split at hrj <;> split at hrl <;> try contradiction
        rename_i h1 h2
        exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
    · contradiction
  · contradiction

private theorem searchLead_ge_minThree {A : Type u} [LinearOrder A]
    (d : Nat) (sub : BlockRule.{u}) {k : Nat} (hk : ¬ k < d)
    (xs : List (Seg A)) (past : List Nat) (i j sc : Nat)
    (hr : (sameLevelSearchLeadRule d sub).rank k xs past i j = some sc) :
    i + 3 ≤ j := by
  simp only [sameLevelSearchLeadRule, hk, ↓reduceIte] at hr
  split at hr
  · cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hr
    | some s =>
      simp only [hf] at hr
      split at hr
      · rename_i hj
        have hi := firstSeedFrom_info hf
        have hjeq := beq_iff_eq.mp hj
        omega
      · contradiction
  · contradiction

private theorem searchLead_ge_contracts {A : Type u} [LinearOrder A]
    (d : Nat) (sub : BlockRule.{u}) {k : Nat} (hk : ¬ k < d)
    (xs : List (Seg A)) (past : List Nat) (i j : Nat)
    (hr : ((sameLevelSearchLeadRule d sub).rank k xs past i j).isSome = true) :
    i < j ∧ j ≤ xs.length := by
  simp only [sameLevelSearchLeadRule, hk, ↓reduceIte] at hr
  split at hr
  · cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hr
    | some s =>
      simp only [hf] at hr
      split at hr
      · rename_i hj
        have hi := firstSeedFrom_info hf
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
        have hlen := (window?_le_len hz).2
        have hjeq := beq_iff_eq.mp hj
        exact ⟨by omega, by omega⟩
      · simp at hr
  · simp at hr

private theorem searchLead_ge_seeded {A : Type u} [LinearOrder A]
    (d : Nat) (sub : BlockRule.{u}) {k : Nat} (hk : ¬ k < d)
    (xs : List (Seg A)) (past : List Nat) (i j : Nat)
    (hr : ((sameLevelSearchLeadRule d sub).rank k xs past i j).isSome = true) :
    i + 3 ≤ j ∧ (List.range (j - i - 2)).any (fun n => CanSeedCenter xs (i + n)) = true := by
  simp only [sameLevelSearchLeadRule, hk, ↓reduceIte] at hr
  split at hr
  · cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hr
    | some s =>
      simp only [hf] at hr
      split at hr
      · rename_i hj
        have hi := firstSeedFrom_info hf
        have hjeq := beq_iff_eq.mp hj
        subst hjeq
        exact ⟨by omega, any_canSeed_of_pos hi.1 (le_refl _) (canSeedCenter_of_window3 hi.2.1)⟩
      · simp at hr
  · simp at hr

private theorem searchLead_ge_preferred {A : Type u} [LinearOrder A]
    (d : Nat) (sub : BlockRule.{u}) {k : Nat} (hkd : k = d)
    (zs : List (Seg A)) (past : List Nat) (i s : Nat)
    (hf : firstSeedFrom zs i = some s) :
    (sameLevelSearchLeadRule d sub).preferred k zs past i (s + 3) = true := by
  have hi := firstSeedFrom_info hf
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
  have hle := (window?_le_len hz).2
  have hrank : (sameLevelSearchLeadRule d sub).rank k zs past i (s + 3) = some 0 := by
    simp [sameLevelSearchLeadRule, hkd, hf]
  unfold BlockRule.preferred
  rw [hrank]
  simp only [show i < s + 3 by omega, hle, and_self, decide_true, Bool.true_and]
  apply List.all_eq_true.mpr
  intro e he
  have hr := (mem_ends (sameLevelSearchLeadRule d sub) k zs he).2.2
  simp only [sameLevelSearchLeadRule, hkd, lt_irrefl, ↓reduceIte, beq_self_eq_true, hf] at hr
  split at hr <;> simp_all

private theorem searchLead_ge_stable {A : Type u} [LinearOrder A]
    (d : Nat) (sub : BlockRule.{u}) {k : Nat} (hk : ¬ k < d)
    (xs ys : List (Seg A)) (past : List Nat) (i j : Nat)
    (hcf : (sameLevelSearchLeadRule d sub).confirmed k xs past i j = true)
    (hpre : xs <+: ys) :
    ((sameLevelSearchLeadRule d sub).rank k xs past i j).isSome = true ∧
    (sameLevelSearchLeadRule d sub).preferred k xs past i j = true ∧
    (sameLevelSearchLeadRule d sub).rank k ys past i j =
      (sameLevelSearchLeadRule d sub).rank k xs past i j ∧
    (sameLevelSearchLeadRule d sub).preferred k ys past i j = true ∧
    (sameLevelSearchLeadRule d sub).confirmed k ys past i j = true := by
  simp only [sameLevelSearchLeadRule, hk, ↓reduceIte] at hcf
  by_cases hkd : k = d
  · subst hkd
    simp only [beq_self_eq_true, ↓reduceIte] at hcf
    cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hcf
    | some s =>
      simp only [hf, beq_iff_eq] at hcf
      subst hcf
      have hfy : firstSeedFrom ys i = some s := firstSeedFrom_prefix hpre hf
      refine ⟨by simp [sameLevelSearchLeadRule, hf],
        searchLead_ge_preferred k sub rfl xs past i s hf,
        by simp [sameLevelSearchLeadRule, hf, hfy],
        searchLead_ge_preferred k sub rfl ys past i s hfy,
        by simp [sameLevelSearchLeadRule, hfy]⟩
  · have hne : (k == d) = false := beq_false_of_ne hkd
    simp [hne] at hcf

end Helpers

section StructuralLaws

/-- 规则级确定性（任意目标深度 `d`）：若委托子规则满足 `Chan.Defs.Level.DeterministicRule`，
则 `Chan.Defs.Level.sameLevelSearchLeadRule d sub` 亦满足。 -/
theorem sameLevelSearchLead_det (d : Nat) (sub : BlockRule.{u}) (hsub : DeterministicRule sub) :
    DeterministicRule (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs past i
  by_cases hk : k < d
  · simpa [BlockRule.ends, BlockRule.preferred, sameLevelSearchLeadRule, hk] using hsub k xs past i
  · exact searchLead_ge_det d sub hk xs past i

/-- 目标深度 `0` 下的规则级确定性：不读取委托子规则 `sub`，无前提成立。 -/
theorem sameLevelSearchLead_zero_det (sub : BlockRule.{u}) :
    DeterministicRule (sameLevelSearchLeadRule 0 sub) := by
  intro A _ k xs past i
  exact searchLead_ge_det 0 sub (Nat.not_lt_zero k) xs past i

/-- 三段下界 `Chan.Proofs.CanonicalTower.MinThree`（任意目标深度 `d`）：若委托子规则满足
`MinThree`，则 `Chan.Defs.Level.sameLevelSearchLeadRule d sub` 亦满足。 -/
theorem sameLevelSearchLead_minThree (d : Nat) (sub : BlockRule.{u}) (hsub : MinThree sub) :
    MinThree (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs past i j sc hr
  by_cases hk : k < d
  · exact hsub k xs past i j sc (by simpa [sameLevelSearchLeadRule, hk] using hr)
  · exact searchLead_ge_minThree d sub hk xs past i j sc hr

/-- 目标深度 `0` 下的三段下界：不读取委托子规则 `sub`，无前提成立。 -/
theorem sameLevelSearchLead_zero_minThree (sub : BlockRule.{u}) :
    MinThree (sameLevelSearchLeadRule 0 sub) := by
  intro A _ k xs past i j sc hr
  exact searchLead_ge_minThree 0 sub (Nat.not_lt_zero k) xs past i j sc hr

/-- 接口律 1（边界收缩 `Chan.Proofs.InterfaceLaws.LawContracts`，任意目标深度 `d`）：
以委托子规则满足 `LawContracts` 为条件。 -/
theorem sameLevelSearchLead_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs past i j hr
  by_cases hk : k < d
  · exact hsub k xs past i j (by simpa [sameLevelSearchLeadRule, hk] using hr)
  · exact searchLead_ge_contracts d sub hk xs past i j hr

/-- 目标深度 `0` 下的接口律 1（边界收缩）：不读取委托子规则 `sub`，无前提成立。 -/
theorem sameLevelSearchLead_zero_contracts (sub : BlockRule.{u}) :
    LawContracts (sameLevelSearchLeadRule 0 sub) := by
  intro A _ k xs past i j hr
  exact searchLead_ge_contracts 0 sub (Nat.not_lt_zero k) xs past i j hr

/-- 接口律 2（块内含核 `Chan.Proofs.InterfaceLaws.LawSeeded`，任意目标深度 `d`）：
以委托子规则满足 `LawSeeded` 为条件。 -/
theorem sameLevelSearchLead_seeded (d : Nat) (sub : BlockRule.{u}) (hsub : LawSeeded sub) :
    LawSeeded (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs past i j hr
  by_cases hk : k < d
  · exact hsub k xs past i j (by simpa [sameLevelSearchLeadRule, hk] using hr)
  · exact searchLead_ge_seeded d sub hk xs past i j hr

/-- 目标深度 `0` 下的接口律 2（块内含核）：不读取委托子规则 `sub`，无前提成立。 -/
theorem sameLevelSearchLead_zero_seeded (sub : BlockRule.{u}) :
    LawSeeded (sameLevelSearchLeadRule 0 sub) := by
  intro A _ k xs past i j hr
  exact searchLead_ge_seeded 0 sub (Nat.not_lt_zero k) xs past i j hr

/-- 接口律 3（保序嵌入不变 `Chan.Proofs.InterfaceLaws.LawOrderInvariant`，任意目标深度 `d`）：
以委托子规则满足 `LawOrderInvariant` 为条件。 -/
theorem sameLevelSearchLead_orderInvariant (d : Nat) (sub : BlockRule.{u})
    (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (sameLevelSearchLeadRule d sub) := by
  intro A B _ _ k xs f past i j
  by_cases hk : k < d
  · simpa [sameLevelSearchLeadRule, hk] using hsub k xs f past i j
  · simp [sameLevelSearchLeadRule, hk, firstSeedFrom_mapEmb f xs i]

/-- 目标深度 `0` 下的接口律 3（保序嵌入不变）：不读取委托子规则 `sub`，无前提成立。 -/
theorem sameLevelSearchLead_zero_orderInvariant (sub : BlockRule.{u}) :
    LawOrderInvariant (sameLevelSearchLeadRule 0 sub) := by
  intro A B _ _ k xs f past i j
  simp [sameLevelSearchLeadRule, firstSeedFrom_mapEmb f xs i]

/-- 接口律 4（镜像对偶不变 `Chan.Proofs.InterfaceLaws.LawMirrorInvariant`，任意目标深度 `d`）：
以委托子规则满足 `LawMirrorInvariant` 为条件。 -/
theorem sameLevelSearchLead_mirrorInvariant (d : Nat) (sub : BlockRule.{u})
    (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs past i j
  by_cases hk : k < d
  · simpa [sameLevelSearchLeadRule, hk] using hsub k xs past i j
  · simp [sameLevelSearchLeadRule, hk, firstSeedFrom_dual xs i]

/-- 目标深度 `0` 下的接口律 4（镜像对偶不变）：不读取委托子规则 `sub`，无前提成立。 -/
theorem sameLevelSearchLead_zero_mirrorInvariant (sub : BlockRule.{u}) :
    LawMirrorInvariant (sameLevelSearchLeadRule 0 sub) := by
  intro A _ k xs past i j
  simp [sameLevelSearchLeadRule, firstSeedFrom_dual xs i]

/-- 接口律 5（确认后前缀延拓稳定 `Chan.Proofs.InterfaceLaws.LawStable`，任意目标深度 `d`）：
以委托子规则满足 `LawStable` 为条件。 -/
theorem sameLevelSearchLead_stable (d : Nat) (sub : BlockRule.{u}) (hsub : LawStable sub) :
    LawStable (sameLevelSearchLeadRule d sub) := by
  intro A _ k xs ys past i j hcf hpre
  by_cases hk : k < d
  · have hcf' : sub.confirmed k xs past i j = true := by
      simpa [sameLevelSearchLeadRule, hk] using hcf
    obtain ⟨a, b, c, e1, e2⟩ := hsub k xs ys past i j hcf' hpre
    have hpref_eq : ∀ zs : List (Seg A),
        (sameLevelSearchLeadRule d sub).preferred k zs past i j = sub.preferred k zs past i j := by
      intro zs
      simp [BlockRule.preferred, BlockRule.ends, sameLevelSearchLeadRule, hk]
    exact ⟨by simpa [sameLevelSearchLeadRule, hk] using a,
           by rw [hpref_eq]; exact b,
           by simpa [sameLevelSearchLeadRule, hk] using c,
           by rw [hpref_eq]; exact e1,
           by simpa [sameLevelSearchLeadRule, hk] using e2⟩
  · exact searchLead_ge_stable d sub hk xs ys past i j hcf hpre

/-- 目标深度 `0` 下的接口律 5（确认后前缀延拓稳定）：不读取委托子规则 `sub`，无前提成立。 -/
theorem sameLevelSearchLead_zero_stable (sub : BlockRule.{u}) :
    LawStable (sameLevelSearchLeadRule 0 sub) := by
  intro A _ k xs ys past i j hcf hpre
  exact searchLead_ge_stable 0 sub (Nat.not_lt_zero k) xs ys past i j hcf hpre

/-- 目标深度 `0` 下的五项接口律合取 `Chan.Defs.Level.InterfaceLaws`：不读取委托子规则 `sub`，
无前提成立。 -/
theorem sameLevelSearchLead_zero_interfaceLaws (sub : BlockRule.{u}) :
    InterfaceLaws (sameLevelSearchLeadRule 0 sub) :=
  interfaceLaws_of_clauses
    (sameLevelSearchLead_zero_contracts sub)
    (sameLevelSearchLead_zero_seeded sub)
    (sameLevelSearchLead_zero_orderInvariant sub)
    (sameLevelSearchLead_zero_mirrorInvariant sub)
    (sameLevelSearchLead_zero_stable sub)

/-- 五项接口律合取 `Chan.Defs.Level.InterfaceLaws`（任意目标深度 `d`）：
以委托子规则满足 `InterfaceLaws` 为条件。 -/
theorem sameLevelSearchLead_interfaceLaws (d : Nat) (sub : BlockRule.{u})
    (hsub : InterfaceLaws sub) :
    InterfaceLaws (sameLevelSearchLeadRule d sub) := by
  intro A B _ _ k xs ys f past i j
  by_cases hk : k < d
  · have h := hsub k xs ys f past i j
    unfold checkStageInterfaceLaws at h ⊢
    simp only [sameLevelSearchLeadRule, hk, ↓reduceIte, BlockRule.preferred, BlockRule.ends] at h ⊢
    exact h
  · unfold checkStageInterfaceLaws
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · cases hr : ((sameLevelSearchLeadRule d sub).rank k xs past i j).isSome with
      | false => exact Or.inl rfl
      | true => exact Or.inr (searchLead_ge_contracts d sub hk xs past i j hr)
    · cases hr : ((sameLevelSearchLeadRule d sub).rank k xs past i j).isSome with
      | false => exact Or.inl rfl
      | true => exact Or.inr (searchLead_ge_seeded d sub hk xs past i j hr)
    · simp [sameLevelSearchLeadRule, hk, firstSeedFrom_mapEmb f xs i]
    · simp [sameLevelSearchLeadRule, hk, firstSeedFrom_dual xs i]
    · cases hcf : (sameLevelSearchLeadRule d sub).confirmed k xs past i j with
      | false => exact Or.inl (Or.inl rfl)
      | true =>
        cases hpf : xs.isPrefixOf ys with
        | false => exact Or.inl (Or.inr rfl)
        | true =>
          right
          have hpre : xs <+: ys := List.isPrefixOf_iff_prefix.mp hpf
          obtain ⟨h1, h2, h3, h4, h5⟩ := searchLead_ge_stable d sub hk xs ys past i j hcf hpre
          exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

/-- 目标深度 `0` 下满足单核延伸界 `Chan.Defs.Level.CarryBoundedProp (sameLevelSearchLeadRule 0 sub) 3`：
块 `[i, s + 3)` 中前导段 `[i, s)` 内任意起点均不成核（`Chan.Defs.Level.extRun` 为 `0`），
而自首核起点 `s` 起块内至多余 `3` 段，故块内任意起点的 `extRun` 不超过 `3`。 -/
theorem sameLevelSearchLead_zero_carryBounded3 (sub : BlockRule.{u}) :
    CarryBoundedProp (sameLevelSearchLeadRule 0 sub) 3 := by
  intro A _ k xs past i
  unfold CarryBounded
  apply List.all_eq_true.mpr
  intro ⟨j, sc⟩ hm
  have ⟨_, hjle, hr⟩ := mem_ends (sameLevelSearchLeadRule 0 sub) k xs hm
  simp only [sameLevelSearchLeadRule, Nat.not_lt_zero, ↓reduceIte] at hr
  split at hr
  · cases hf : firstSeedFrom xs i with
    | none => simp [hf] at hr
    | some s =>
      simp only [hf] at hr
      split at hr
      · rename_i hj
        have hjeq := beq_iff_eq.mp hj
        subst hjeq
        have hi := firstSeedFrom_info hf
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        unfold blockExtWithin
        apply List.all_eq_true.mpr
        intro start hstart
        have hst := List.mem_range.mp hstart
        simp only [List.extract, List.length_take, List.length_drop] at hst
        simp only [decide_eq_true_eq]
        by_cases hlt : i + start < s
        · have hno := hi.2.2 (i + start) (by omega) hlt
          have hle_ext : extRun (xs.extract i (s + 3)) start = 0 := by
            unfold extRun
            cases hdrop : (xs.extract i (s + 3)).drop start with
            | nil => rfl
            | cons a rest =>
              cases rest with
              | nil => rfl
              | cons b rest2 =>
                cases rest2 with
                | nil => rfl
                | cons c tail =>
                  dsimp only
                  split
                  · rename_i hsb
                    exfalso
                    have hdrop_len : ((xs.extract i (s + 3)).drop start).length = s + 3 - i - start := by
                      simp [List.extract]; omega
                    have hge3 : 3 ≤ ((xs.extract i (s + 3)).drop start).length := by
                      rw [hdrop]; simp
                    have hget : ∀ m (_ : m < 3),
                        ((xs.extract i (s + 3)).drop start)[m]'(by omega) =
                          xs[i + start + m]'(by omega) := by
                      intro m _
                      simp only [List.getElem_drop, List.extract, List.getElem_take]
                      congr 1; omega
                    have ha : xs[i + start]? = some a := by
                      rw [List.getElem?_eq_getElem (by omega)]
                      have := hget 0 (by omega)
                      simp only [Nat.add_zero] at this
                      rw [← this]; simp [hdrop]
                    have hb : xs[i + start + 1]? = some b := by
                      rw [List.getElem?_eq_getElem (by omega)]
                      have := hget 1 (by omega)
                      rw [← this]; simp [hdrop]
                    have hc : xs[i + start + 2]? = some c := by
                      rw [List.getElem?_eq_getElem (by omega)]
                      have := hget 2 (by omega)
                      rw [← this]; simp [hdrop]
                    have hcan : CanSeedCenter xs (i + start) = true := by
                      unfold CanSeedCenter
                      rw [ha, hb, hc]
                      exact decide_eq_true hsb
                    have hw := (window3_isSome_iff_canSeed xs (i + start)).mpr hcan
                    rw [hw] at hno; contradiction
                  · rfl
          omega
        · have hrem : ((xs.extract i (s + 3)).drop start).length ≤ 3 := by
            simp [List.extract]; omega
          unfold extRun
          cases hdrop : (xs.extract i (s + 3)).drop start with
          | nil => simp
          | cons a rest =>
            cases rest with
            | nil => simp
            | cons b rest2 =>
              cases rest2 with
              | nil => simp
              | cons c tail =>
                have htail : tail.length = 0 := by
                  rw [hdrop] at hrem
                  simp only [List.length_cons] at hrem
                  omega
                have ht0 : tail = [] := List.eq_nil_of_length_eq_zero htail
                subst ht0
                dsimp only
                split <;> simp
      · contradiction
  · contradiction

end StructuralLaws

section CanonicalTowerAndNonempty

/-- 规范塔存在且切点唯一 `Chan.Proofs.CanonicalTower.LocalCanonicalUnique`（任意目标深度 `d`）：
以委托子规则满足 `Chan.Defs.Level.DeterministicRule` 与 `Chan.Proofs.CanonicalTower.MinThree`
为充分条件，对任意 `dir : Chan.Defs.Level.CoarseDirPolicy` 与 `base : Chan.Defs.Alt.AltSeq P` 成立。 -/
theorem localCanonical_sameLevelSearchLead_unique {P : Type u} [LinearOrder P]
    (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub)
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (sameLevelSearchLeadRule d sub) dir base :=
  localCanonical_exists_unique
    (sameLevelSearchLead_det d sub hd)
    (sameLevelSearchLead_minThree d sub hm (A := P))

/-- 目标深度 `0` 下的规范塔存在且切点唯一：不依赖委托子规则 `sub`，对任意 `dir` 与 `base` 成立。 -/
theorem localCanonical_sameLevelSearchLead_zero_unique {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (sameLevelSearchLeadRule 0 sub) dir base :=
  localCanonical_exists_unique
    (sameLevelSearchLead_zero_det sub)
    (sameLevelSearchLead_zero_minThree sub (A := P))

/-- 目标深度 `0` 下规范分解的存在且对象相等唯一性（无子规则前提）。 -/
theorem localCanonical_sameLevelSearchLead_zero_eq {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    ∃ a : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base,
      ∀ b : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base, a = b :=
  localCanonical_exists_eq_of_unique (localCanonical_sameLevelSearchLead_zero_unique sub)

/-- 顶层规范唯一规格 `Chan.Defs.Limits.CanonicalUniqueSpec`（任意目标深度 `d`）：
以委托子规则满足 `DeterministicRule` 与 `MinThree` 为充分条件。 -/
theorem canonicalUniqueSpec_sameLevelSearchLead {P : Type u} [LinearOrder P]
    (extract : History P → AltSeq P) (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub) {dir : CoarseDirPolicy} :
    CanonicalUniqueSpec (sameLevelSearchLeadRule d sub) dir extract :=
  canonicalUniqueSpec_of_det_minThree extract
    (sameLevelSearchLead_det d sub hd)
    (sameLevelSearchLead_minThree d sub hm)

/-- 目标深度 `0` 下的顶层规范唯一规格 `Chan.Defs.Limits.CanonicalUniqueSpec`（无子规则前提）。 -/
theorem canonicalUniqueSpec_sameLevelSearchLead_zero {P : Type u} [LinearOrder P]
    (extract : History P → AltSeq P) (sub : BlockRule.{u}) {dir : CoarseDirPolicy} :
    CanonicalUniqueSpec (sameLevelSearchLeadRule 0 sub) dir extract :=
  canonicalUniqueSpec_of_det_minThree extract
    (sameLevelSearchLead_zero_det sub)
    (sameLevelSearchLead_zero_minThree sub)

/-- 目标深度 `0` 下规范塔非空的充要条件：对任意 `dir`、`base : Chan.Defs.Alt.AltSeq P` 与
规范塔 `t : Chan.Defs.Level.LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base`，
`t.val.cuts ≠ []` 当且仅当 `(Chan.Defs.Level.firstSeedFrom base.items 0).isSome = true`。 -/
theorem sameLevelSearchLead_zero_nonempty_iff {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base) :
    t.val.cuts ≠ [] ↔ (firstSeedFrom base.items 0).isSome = true := by
  constructor
  · intro hne
    have hends : (sameLevelSearchLeadRule 0 sub).ends 0 base.items [] 0 ≠ [] := by
      intro he
      obtain ⟨_, _, huniq⟩ := emptyTower_unique (r := sameLevelSearchLeadRule 0 sub) (dir := dir) he
      exact hne (huniq t)
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hends
    obtain ⟨_, _, hr⟩ := mem_ends (sameLevelSearchLeadRule 0 sub) 0 base.items hm
    simp only [sameLevelSearchLeadRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true] at hr
    cases hf : firstSeedFrom base.items 0 with
    | none => simp [hf] at hr
    | some s => rfl
  · intro hsome hnil
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    have hi := firstSeedFrom_info hs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hlen := (window?_le_len hz).2
    have hr : (sameLevelSearchLeadRule 0 sub).rank 0 base.items [] 0 (s + 3) = some 0 := by
      simp [sameLevelSearchLeadRule, hs]
    have hmem : (s + 3, 0) ∈ (sameLevelSearchLeadRule 0 sub).ends 0 base.items [] 0 :=
      ranked_mem (sameLevelSearchLeadRule 0 sub) (by omega) hlen hr
    have hrun : Run (sameLevelSearchLeadRule 0 sub) dir 0 (Stage.bottom base) t.val.cuts :=
      run_of_localCanonical t.val t.property.2
    rw [hnil] at hrun
    cases hrun with
    | top he =>
      simp only [Stage.bottom] at he
      rw [he] at hmem
      simp at hmem

end CanonicalTowerAndNonempty

section AgreementWithSameLevel

variable {P : Type u} [LinearOrder P]

private theorem run_single_layer_iff {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (hstop1 : ∀ ys : List (Seg P), r.ends 1 ys [] 0 = [])
    {cuts : List (List Nat)} (hrun : Run r dir 0 (Stage.bottom base) cuts) :
    (cuts = [] ∧ r.ends 0 base.items [] 0 = []) ∨
    (∃ j js, cuts = [0 :: j :: js] ∧ Walk r 0 base.items [] 0 (j :: js)) := by
  cases hrun with
  | top he => exact Or.inl ⟨rfl, he⟩
  | @next _ _ row tail lc up hasc hdet hrest =>
    right
    cases hrest with
    | top _ =>
      obtain ⟨wtail, rfl, hw⟩ := blocks_walk r 0 base.items hdet
      have hlen := (ascend_info (Stage.bottom base) row (0 :: wtail) up hasc).1
      cases wtail with
      | nil => simp at hlen
      | cons j js =>
        have hrow : row = 0 :: j :: js := by
          have hr := (ascend_info (Stage.bottom base) row (0 :: j :: js) up hasc).2
          have hget : ∀ m ∈ 0 :: j :: js, (Stage.bottom base).raw[m]?.getD 0 = m := by
            intro m hm
            have hbound : m ≤ base.items.length := by
              have ⟨_, hsub, _⟩ := walk_geometry r 0 base.items dir hw (Nat.zero_le _)
              exact hsub m hm
            simp [Stage.bottom, List.getElem?_range (by omega : m < base.items.length + 1)]
          rw [hr]
          conv_rhs => rw [← List.map_id (l := 0 :: j :: js)]
          exact List.map_congr_left (fun m hm => hget m hm)
        subst hrow
        exact ⟨j, js, rfl, hw⟩
    | next hasc2 hdet2 _ =>
      exact False.elim (initial_nonempty r 1 hasc2 hdet2 (hstop1 up.items))

private theorem cuts_eq_iff_walk_eq {r1 r2 : BlockRule.{u}} {dir : CoarseDirPolicy}
    {base : AltSeq P}
    (hstop1 : ∀ ys : List (Seg P), r1.ends 1 ys [] 0 = [])
    (hstop2 : ∀ ys : List (Seg P), r2.ends 1 ys [] 0 = [])
    (t1 : LocalCanonicalDecomp r1 dir base) (t2 : LocalCanonicalDecomp r2 dir base) :
    t1.val.cuts = t2.val.cuts ↔
      ∃ tail, Walk r1 0 base.items [] 0 tail ∧ Walk r2 0 base.items [] 0 tail := by
  have h1 := run_single_layer_iff hstop1 (run_of_localCanonical t1.val t1.property.2)
  have h2 := run_single_layer_iff hstop2 (run_of_localCanonical t2.val t2.property.2)
  constructor
  · intro heq
    rcases h1 with ⟨hc1, he1⟩ | ⟨j1, js1, hc1, hw1⟩
    · rcases h2 with ⟨_, he2⟩ | ⟨j2, js2, hc2, _⟩
      · exact ⟨[], .stop he1, .stop he2⟩
      · rw [hc1, hc2] at heq; simp at heq
    · rcases h2 with ⟨hc2, _⟩ | ⟨j2, js2, hc2, hw2⟩
      · rw [hc1, hc2] at heq; simp at heq
      · rw [hc1, hc2] at heq
        simp only [List.cons.injEq, and_true, true_and] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨j1 :: js1, hw1, hw2⟩
  · rintro ⟨tail, hw1, hw2⟩
    rcases h1 with ⟨hc1, he1⟩ | ⟨j1, js1, hc1, hw1'⟩
    · have hnil : tail = [] := walk_unique r1 0 base.items hw1 (.stop he1)
      subst hnil
      rcases h2 with ⟨hc2, _⟩ | ⟨j2, js2, hc2, hw2'⟩
      · rw [hc1, hc2]
      · have := walk_unique r2 0 base.items hw2 hw2'; simp at this
    · have hteq : tail = j1 :: js1 := walk_unique r1 0 base.items hw1 hw1'
      subst hteq
      rcases h2 with ⟨_, he2⟩ | ⟨j2, js2, hc2, hw2'⟩
      · have := walk_unique r2 0 base.items hw2 (.stop he2); simp at this
      · have hjeq := walk_unique r2 0 base.items hw2 hw2'
        rw [hc1, hc2, hjeq]

/-- 辅助定义：`Chan.Defs.Level.sameLevelRule 0` 从位置 `i` 每次进三所得的步进尾切点表。 -/
def sameLevelTailAux (xs : List (Seg P)) (i : Nat) : List Nat :=
  if h : (Center.window? xs i (i + 3)).isSome = true then
    have : xs.length - (i + 3) < xs.length - i := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      have := (window?_le_len hz).2; omega
    (i + 3) :: sameLevelTailAux xs (i + 3)
  else []
termination_by xs.length - i

/-- 辅助定义：`Chan.Defs.Level.sameLevelRule 0` 从位置 `i` 每次进三、停在首个不成核位置所得的终止下标。 -/
def sameLevelStopAux (xs : List (Seg P)) (i : Nat) : Nat :=
  if h : (Center.window? xs i (i + 3)).isSome = true then
    have : xs.length - (i + 3) < xs.length - i := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      have := (window?_le_len hz).2; omega
    sameLevelStopAux xs (i + 3)
  else i
termination_by xs.length - i

/-- 辅助定义：`Chan.Defs.Level.sameLevelRule 0` 从起点 `0` 每次进三、停在首个不成核位置所得的位置。 -/
def sameLevelStop (xs : List (Seg P)) : Nat := sameLevelStopAux xs 0

private theorem sameLevelStopAux_not_seed (xs : List (Seg P)) (i : Nat) :
    (Center.window? xs (sameLevelStopAux xs i) (sameLevelStopAux xs i + 3)).isSome = false := by
  unfold sameLevelStopAux
  split
  · rename_i h
    have : xs.length - (i + 3) < xs.length - i := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      have := (window?_le_len hz).2; omega
    exact sameLevelStopAux_not_seed xs (i + 3)
  · rename_i h; exact Bool.eq_false_iff.mpr h
termination_by xs.length - i

/-- `Chan.Proofs.SameLevelSearchLead.sameLevelStop` 处的三段窗口不成核。 -/
theorem sameLevelStop_not_seed (xs : List (Seg P)) :
    (Center.window? xs (sameLevelStop xs) (sameLevelStop xs + 3)).isSome = false :=
  sameLevelStopAux_not_seed xs 0

private theorem sameLevelTailAux_getLast? (xs : List (Seg P)) (i : Nat) :
    (i :: sameLevelTailAux xs i).getLast? = some (sameLevelStopAux xs i) := by
  unfold sameLevelTailAux sameLevelStopAux
  split
  · rename_i h
    have : xs.length - (i + 3) < xs.length - i := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      have := (window?_le_len hz).2; omega
    have ih := sameLevelTailAux_getLast? xs (i + 3)
    simpa [List.getLast?_cons_cons] using ih
  · rfl
termination_by xs.length - i

private theorem sameLevelTailAux_eq_nil_iff (xs : List (Seg P)) (i : Nat) :
    sameLevelTailAux xs i = [] ↔ sameLevelStopAux xs i = i := by
  unfold sameLevelTailAux sameLevelStopAux
  split
  · rename_i h
    have hge : ∀ k, k ≤ sameLevelStopAux xs k := by
      intro k
      fun_induction sameLevelStopAux xs k with
      | case1 k h' _ ih => omega
      | case2 k _ => exact le_refl k
    have : i + 3 ≤ sameLevelStopAux xs (i + 3) := hge (i + 3)
    constructor
    · intro hc; simp at hc
    · intro heq; dsimp only at heq; omega
  · simp

private theorem sameLevel_walk_eq (sub : BlockRule.{u}) (xs : List (Seg P)) (p : List Nat) (i : Nat) :
    Walk (sameLevelRule 0 sub) 0 xs p i (sameLevelTailAux xs i) := by
  unfold sameLevelTailAux
  split
  · rename_i hw
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    have hr : (sameLevelRule 0 sub).rank 0 xs p i (i + 3) = some 0 := by
      simp [sameLevelRule, hz]
    have hwin : winners (sameLevelRule 0 sub) 0 xs p i = [i + 3] :=
      winners_singleton_of_unique_rank (by omega) hlen hr (fun t ht => by
        simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and]
        have hne : (t == i + 3) = false := beq_false_of_ne ht
        simp [hne])
    have : xs.length - (i + 3) < xs.length - i := by omega
    exact .step hwin (sameLevel_walk_eq sub xs (i :: p) (i + 3))
  · rename_i hnot
    apply Walk.stop
    exact ends_eq_nil_of_all_none _ 0 xs p i (fun j => by
      simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      split
      · rename_i hc
        have ⟨hj, hw⟩ := Bool.and_eq_true_iff.mp hc
        have hjeq := beq_iff_eq.mp hj
        subst hjeq
        exact False.elim (hnot hw)
      · rfl)
termination_by xs.length - i

private theorem searchLead_walk_eq_sameLevelTail_iff (sub : BlockRule.{u}) (xs : List (Seg P))
    (p : List Nat) (i : Nat) :
    Walk (sameLevelSearchLeadRule 0 sub) 0 xs p i (sameLevelTailAux xs i) ↔
      firstSeedFrom xs (sameLevelStopAux xs i) = none := by
  unfold sameLevelTailAux sameLevelStopAux
  split
  · rename_i hw
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
    have hlen := (window?_le_len hz).2
    have hfs : firstSeedFrom xs i = some i := (firstSeedFrom_eq_some_self_iff xs i).mpr hw
    have hr : (sameLevelSearchLeadRule 0 sub).rank 0 xs p i (i + 3) = some 0 := by
      simp [sameLevelSearchLeadRule, hfs]
    have hwin : winners (sameLevelSearchLeadRule 0 sub) 0 xs p i = [i + 3] :=
      winners_singleton_of_unique_rank (by omega) hlen hr (fun t ht => by
        simp only [sameLevelSearchLeadRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, hfs]
        have hne : (t == i + 3) = false := beq_false_of_ne ht
        simp [hne])
    have : xs.length - (i + 3) < xs.length - i := by omega
    have ih := searchLead_walk_eq_sameLevelTail_iff sub xs (i :: p) (i + 3)
    constructor
    · intro w
      cases w with
      | step hw' wtail =>
        rw [hwin] at hw'
        simp at hw'
        exact ih.mp wtail
    · intro hnone
      exact .step hwin (ih.mpr hnone)
  · rename_i hnot
    constructor
    · intro w
      cases w with
      | stop hends =>
        cases hf : firstSeedFrom xs i with
        | none => rfl
        | some s =>
          exfalso
          have hi := firstSeedFrom_info hf
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hi.2.1
          have hlen := (window?_le_len hz).2
          have hr : (sameLevelSearchLeadRule 0 sub).rank 0 xs p i (s + 3) = some 0 := by
            simp [sameLevelSearchLeadRule, hf]
          have hm : (s + 3, 0) ∈ (sameLevelSearchLeadRule 0 sub).ends 0 xs p i :=
            ranked_mem (sameLevelSearchLeadRule 0 sub) (by omega) hlen hr
          rw [hends] at hm; simp at hm
    · intro hnone
      apply Walk.stop
      exact ends_eq_nil_of_all_none _ 0 xs p i (fun j => by
        simp [sameLevelSearchLeadRule, hnone])
termination_by xs.length - i

private theorem stop1_sameLevel (sub : BlockRule.{u}) (ys : List (Seg P)) :
    (sameLevelRule 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [sameLevelRule])

private theorem stop1_searchLead (sub : BlockRule.{u}) (ys : List (Seg P)) :
    (sameLevelSearchLeadRule 0 sub).ends 1 ys [] 0 = [] :=
  ends_eq_nil_of_all_none _ 1 ys [] 0 (fun j => by simp [sameLevelSearchLeadRule])

/-- `Chan.Proofs.SameLevelSearchLead.sameLevelStop` 与 `Chan.Defs.Level.sameLevelRule 0 sub`
规范塔行的关系：规范塔为空时停下位置为 `0`；规范塔非空时恰有一行
`0 :: sameLevelTailAux base.items 0`，且该行末切点为 `sameLevelStop base.items`。 -/
theorem sameLevel_zero_canonical_row_and_stop (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (tA : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base) :
    (tA.val.cuts = [] ∧ sameLevelStop base.items = 0) ∨
    (∃ j js, tA.val.cuts = [0 :: j :: js] ∧
      j :: js = sameLevelTailAux base.items 0 ∧
      (0 :: j :: js).getLast? = some (sameLevelStop base.items)) := by
  have h1 := run_single_layer_iff (stop1_sameLevel sub) (run_of_localCanonical tA.val tA.property.2)
  have hwA := sameLevel_walk_eq sub base.items [] 0
  rcases h1 with ⟨hc, he⟩ | ⟨j, js, hc, hw⟩
  · left
    have hnil : sameLevelTailAux base.items 0 = [] :=
      walk_unique (sameLevelRule 0 sub) 0 base.items hwA (.stop he)
    exact ⟨hc, (sameLevelTailAux_eq_nil_iff base.items 0).mp hnil⟩
  · right
    have heq : j :: js = sameLevelTailAux base.items 0 :=
      walk_unique (sameLevelRule 0 sub) 0 base.items hw hwA
    have hlast : (0 :: j :: js).getLast? = some (sameLevelStop base.items) := by
      rw [heq]
      exact sameLevelTailAux_getLast? base.items 0
    exact ⟨j, js, hc, heq, hlast⟩

/-- 目标深度 `0` 下 `Chan.Defs.Level.sameLevelRule` 与 `Chan.Defs.Level.sameLevelSearchLeadRule`
的一致域充要定理：同一 `dir` 与 `base : Chan.Defs.Alt.AltSeq P` 上，两规则规范塔切点表相等，
当且仅当从 `sameLevelRule 0 sub` 停下的位置 `Chan.Proofs.SameLevelSearchLead.sameLevelStop base.items`
起再找不到核（`Chan.Defs.Level.firstSeedFrom base.items (sameLevelStop base.items) = none`）。 -/
theorem sameLevel_eq_searchLead_zero_iff (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (tA : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base)
    (tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base) :
    tA.val.cuts = tB.val.cuts ↔ firstSeedFrom base.items (sameLevelStop base.items) = none := by
  rw [cuts_eq_iff_walk_eq (stop1_sameLevel sub) (stop1_searchLead sub) tA tB]
  constructor
  · rintro ⟨tail, hwA, hwB⟩
    have heq := walk_unique (sameLevelRule 0 sub) 0 base.items hwA
      (sameLevel_walk_eq sub base.items [] 0)
    subst heq
    exact (searchLead_walk_eq_sameLevelTail_iff sub base.items [] 0).mp hwB
  · intro hnone
    exact ⟨sameLevelTailAux base.items 0, sameLevel_walk_eq sub base.items [] 0,
      (searchLead_walk_eq_sameLevelTail_iff sub base.items [] 0).mpr hnone⟩

/-- 段数不超过 `3` 时，目标深度 `0` 的 `Chan.Defs.Level.sameLevelRule` 与
`Chan.Defs.Level.sameLevelSearchLeadRule` 在同一 `dir` 与 `base : Chan.Defs.Alt.AltSeq P`
上的规范塔切点表相等。 -/
theorem sameLevel_eq_searchLead_zero_of_len_le_3 (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (hle : base.items.length ≤ 3)
    (tA : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base)
    (tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base) :
    tA.val.cuts = tB.val.cuts := by
  rw [sameLevel_eq_searchLead_zero_iff sub tA tB]
  apply (firstSeedFrom_eq_none_iff base.items (sameLevelStop base.items)).mpr
  intro m hm
  by_cases hm0 : m = 0
  · subst hm0
    have hs0 : sameLevelStop base.items = 0 := by
      unfold sameLevelStop at hm ⊢; omega
    have hnot := sameLevelStop_not_seed base.items
    rw [hs0] at hnot
    exact hnot
  · cases hw : Center.window? base.items m (m + 3) with
    | none => rfl
    | some z =>
      have := (window?_le_len hw).2
      omega

private theorem run_take_eq_of_lt_depth {r1 r2 : BlockRule.{u}} {dir : CoarseDirPolicy}
    {d : Nat}
    (hsame : ∀ k < d, ∀ (xs : List (Seg P)) (past : List Nat) (i j : Nat),
      r1.rank k xs past i j = r2.rank k xs past i j)
    {k : Nat} {s : Stage P} {a b : List (List Nat)}
    (ha : Run r1 dir k s a) (hb : Run r2 dir k s b) :
    a.take (d - k) = b.take (d - k) := by
  induction ha generalizing b with
  | @top k s he1 =>
    by_cases hkd : k < d
    · have hends : r1.ends k s.items [] 0 = r2.ends k s.items [] 0 := by
        unfold BlockRule.ends
        congr 1; funext j; rw [hsame k hkd s.items [] 0 j]
      cases hb with
      | top => simp
      | next hs2 hdet2 _ =>
        exact False.elim (initial_nonempty r2 k hs2 hdet2 (hends.symm.trans he1))
    · have : d - k = 0 := by omega
      simp [this]
  | @next k s row1 tail1 lc1 up1 hasc1 hdet1 hrest1 ih =>
    by_cases hkd : k < d
    · have hends : ∀ past i, r1.ends k s.items past i = r2.ends k s.items past i := by
        intro past i
        unfold BlockRule.ends
        congr 1; funext j; rw [hsame k hkd s.items past i j]
      have hpref : ∀ past i j, r1.preferred k s.items past i j = r2.preferred k s.items past i j := by
        intro past i j
        unfold BlockRule.preferred
        rw [hsame k hkd s.items past i j, hends past i]
      have hdet1_r2 : DeterministicBlocks r2 k s.items lc1 = true := by
        unfold DeterministicBlocks at hdet1 ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdet1 ⊢
        refine ⟨hdet1.1, fun q hq => ?_⟩
        have hq' := hdet1.2 q hq
        simpa only [hends, hpref] using hq'
      cases hb with
      | top he2 =>
        exact False.elim (initial_nonempty r2 k hasc1 hdet1_r2 he2)
      | @next _ _ row2 tail2 lc2 up2 hasc2 hdet2 hrest2 =>
        have hlc : lc1 = lc2 := unique_local_row r2 k s.items hdet1_r2 hdet2
        subst hlc
        have hrow : row1 = row2 :=
          (ascend_info s row1 lc1 up1 hasc1).2.trans (ascend_info s row2 lc1 up2 hasc2).2.symm
        subst hrow
        rw [hasc1] at hasc2
        simp only [Option.some.injEq, Prod.mk.injEq] at hasc2
        obtain ⟨_, hup⟩ := hasc2
        subst hup
        have hsub : d - k = (d - (k + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons, List.take_succ_cons, ih hrest2]
    · have : d - k = 0 := by omega
      simp [this]

/-- 一般目标深度 `d` 下，委托同一子规则 `sub` 的 `Chan.Defs.Level.sameLevelRule d sub` 与
`Chan.Defs.Level.sameLevelSearchLeadRule d sub` 在深度小于 `d` 的各层评分逐点一致，
因而规范塔切点表的前 `d` 层完全相等。 -/
theorem sameLevel_eq_searchLead_prefix_layers (d : Nat) (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (tA : LocalCanonicalDecomp (sameLevelRule d sub) dir base)
    (tB : LocalCanonicalDecomp (sameLevelSearchLeadRule d sub) dir base) :
    tA.val.cuts.take d = tB.val.cuts.take d := by
  have hsame : ∀ k < d, ∀ (xs : List (Seg P)) (past : List Nat) (i j : Nat),
      (sameLevelRule d sub).rank k xs past i j =
        (sameLevelSearchLeadRule d sub).rank k xs past i j := by
    intro k hk xs past i j
    simp [sameLevelRule, sameLevelSearchLeadRule, hk]
  simpa using run_take_eq_of_lt_depth hsame
    (run_of_localCanonical tA.val tA.property.2)
    (run_of_localCanonical tB.val tB.property.2)

end AgreementWithSameLevel

section ZigzagLeadLength

variable {P : Type u} [LinearOrder P]

private theorem zigzag_get_joined (z : Zigzag P) {i : Nat} (hi : i + 1 < z.val.items.length) :
    (z.val.items[i]'(by omega)).zigEnd = (z.val.items[i + 1]'hi).zigStart := by
  have hlen : (z.val.items.zip z.val.items.tail).length = z.val.items.length - 1 := by simp
  have hidx : i < (z.val.items.zip z.val.items.tail).length := by omega
  have hmem := List.getElem_mem hidx
  have hget : (z.val.items.zip z.val.items.tail)[i]'hidx =
      (z.val.items[i]'(by omega), z.val.items[i + 1]'hi) := by
    simp [List.getElem_zip, List.getElem_tail]
  rw [hget] at hmem
  exact z.property _ hmem

private theorem zigzag_get_alt (z : Zigzag P) {i : Nat} (hi : i + 1 < z.val.items.length) :
    (z.val.items[i]'(by omega)).dir ≠ (z.val.items[i + 1]'hi).dir := by
  have hchain := List.isChain_iff_getElem.mp z.val.alternating
  exact hchain i (by omega)

/-- 共端交替折线 `Chan.Defs.Alt.Zigzag P` 上的四段成核引理：对任意起点 `i`，若余量至少四段
（`i + 4 ≤ z.val.items.length`），则 `i` 处或 `i + 1` 处的三段窗口必至少有一个成核。
本定理依赖 `Zigzag` 的共端与交替两项前提，不适用于一般的上层非共端段列。 -/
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
  have hcs0 : CanSeedCenter z.val.items i =
      decide (max (max s0.range.lo s1.range.lo) s2.range.lo ≤
        min (min s0.range.hi s1.range.hi) s2.range.hi) := by
    unfold CanSeedCenter
    rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)]
    rfl
  have hcs1 : CanSeedCenter z.val.items (i + 1) =
      decide (max (max s1.range.lo s2.range.lo) s3.range.lo ≤
        min (min s1.range.hi s2.range.hi) s3.range.hi) := by
    unfold CanSeedCenter
    rw [List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 3 < z.val.items.length)]
    rfl
  by_cases hseed0 : max (max s0.range.lo s1.range.lo) s2.range.lo ≤
      min (min s0.range.hi s1.range.hi) s2.range.hi
  · left; rw [hcs0]; exact decide_eq_true hseed0
  · right; rw [hcs1]; apply decide_eq_true
    cases hd0 : s0.dir <;> cases hd1 : s1.dir <;> cases hd2 : s2.dir <;> cases hd3 : s3.dir <;>
      (try exact False.elim (h01_d (hd0.trans hd1.symm))) <;>
      (try exact False.elim (h12_d (hd1.trans hd2.symm))) <;>
      (try exact False.elim (h23_d (hd2.trans hd3.symm)))
    · simp only [Seg.zigStart, Seg.zigEnd, hd0, hd1, hd2, hd3] at h01_j h12_j h23_j
      have hord0 := s0.range.ordered
      have hord1 := s1.range.ordered
      have hord2 := s2.range.ordered
      have hord3 := s3.range.ordered
      have hlt : min (min s0.range.hi s1.range.hi) s2.range.hi <
          max (max s0.range.lo s1.range.lo) s2.range.lo := lt_of_not_ge hseed0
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
    · simp only [Seg.zigStart, Seg.zigEnd, hd0, hd1, hd2, hd3] at h01_j h12_j h23_j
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

/-- 共端交替折线 `Chan.Defs.Alt.Zigzag P` 上的前导长度界：在从起点 `i` 找得到首核 `s`
（`Chan.Defs.Level.firstSeedFrom z.val.items i = some s`）的前提下，必有 `s = i` 或 `s = i + 1`
（前导至多一段）。不适用于一般非共端或非交替段列。 -/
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

/-- 共端交替折线 `Chan.Defs.Alt.Zigzag P` 上从起点 `0` 找得到首核的充要条件：
`(Chan.Defs.Level.firstSeedFrom z.val.items 0).isSome = true` 当且仅当段数至少 `4`，
或段数恰好 `3` 且起点 `0` 成核。 -/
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
    apply (firstSeedFrom_isSome_iff_exists_canSeed z.val.items 0).mpr
    rcases h with h4 | ⟨_, hseed⟩
    · rcases zigzag_seed_or_next_seed z h4 with h0 | h1
      · exact ⟨0, le_refl 0, h0⟩
      · exact ⟨1, by omega, h1⟩
    · exact ⟨0, le_refl 0, hseed⟩

/-- 共端交替折线 `Chan.Defs.Alt.Zigzag P` 上，目标深度 `0` 的
`Chan.Defs.Level.sameLevelSearchLeadRule` 规范塔非空，当且仅当段数至少 `4`，
或段数恰好 `3` 且起点 `0` 成核。 -/
theorem sameLevelSearchLead_zero_nonempty_zigzag_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy}
    (z : Zigzag P) (t : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir z.val) :
    t.val.cuts ≠ [] ↔
      4 ≤ z.val.items.length ∨ (z.val.items.length = 3 ∧ CanSeedCenter z.val.items 0 = true) :=
  (sameLevelSearchLead_zero_nonempty_iff sub t).trans (zigzag_firstSeedFrom_isSome_iff z)

end ZigzagLeadLength

section RelationWithCleanSplit

variable {P : Type u} [LinearOrder P]

/-- 与 `Chan.Defs.Level.cleanSplitRule` 的首块关系：当 `Chan.Defs.Level.evalCleanSplitState xs past i = .fresh`、
`Chan.Defs.Level.firstSeedFrom xs i = some s` 且 `Chan.Defs.Level.cleanNineAt xs s = true` 时，
`cleanSplitRule` 在任意层 `k` 仅对 `s + 3` 给出合法评分（`some 2`），
将首核之前的段 `[i, s)` 并入首块 `[i, s + 3)`；目标深度 `0` 的
`Chan.Defs.Level.sameLevelSearchLeadRule` 在同一位置亦以 `s + 3` 为块尾（`some 0`）。 -/
theorem cleanSplitRule_first_block_absorbs_lead (k : Nat) (xs : List (Seg P)) (past : List Nat)
    {i s : Nat}
    (hst : evalCleanSplitState xs past i = .fresh)
    (hseed : firstSeedFrom xs i = some s)
    (hclean : cleanNineAt xs s = true) :
    cleanSplitRule.rank k xs past i (s + 3) = some 2 ∧
    (∀ j, (cleanSplitRule.rank k xs past i j).isSome = true → j = s + 3) ∧
    (sameLevelSearchLeadRule 0 cleanSplitRule).rank 0 xs past i (s + 3) = some 0 := by
  have ht := cleanSplit_online_timing_cleanNine k xs past hst hseed hclean
  refine ⟨ht.1, ?_, by simp [sameLevelSearchLeadRule, hseed]⟩
  intro j hj
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hj
  change cleanSplitScore xs past i j = some sc at hsc
  unfold cleanSplitScore at hsc
  cases hc : cleanSplitClass xs past i j with
  | none => simp [hc] at hsc
  | some cls =>
    unfold cleanSplitClass at hc
    split at hc
    · contradiction
    · simp only [hst, hseed] at hc
      split at hc
      · contradiction
      · simp at hc
        exact hc.1

end RelationWithCleanSplit

end Chan.Proofs.SameLevelSearchLead
