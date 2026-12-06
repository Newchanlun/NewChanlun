module

public import Chan.Proofs.CanonicalTowerBase
public import Dual2493.PartB2InterfaceLaws

/-!
# 三条现行规则的规范塔存在唯一、规格闭环与新规格边界见证

本模块承接 `#2486`（依据 `#2475`），证明以下内容：

1. 对任意九段参数的 `carryNineRule`、位于 `Type 0` 的 `noCapRule`、以及以二者为委托的任意目标深度
   `sameLevelRule`，在任意有限方向交替段列 `AltSeq`（不要求相邻段共端）上存在主干
   `Chan.Defs.Level.LocalCanonicalDecomp`，任意两座规范塔切点相同且子类型对象相等；
   目标深度 0 的 `sameLevelRule 0 sub` 不调用子规则，对任意 `sub` 无条件成立。
2. 三条现行规则满足主干无自由参数的 `Chan.Defs.Limits.CanonicalUniqueSpec`，并结合
   `Chan.Proofs.InterfaceLaws` 导出不带未证接口律前件的闭环存在唯一（塔对象相等）定理。
3. 新规格的边界与非空真见证：违反接口律的 `badNoLawsRule` 使主干 `CanonicalUniqueSpec`
   因前件为假而空真；满足五项接口律的 `silentRule` 在每个输入上只产生唯一空塔。
   主干规格固定的是局部规范塔的存在与切点唯一，不规定塔非空，也不能单独用来验收规则质量。
-/

@[expose] public section

namespace Dual2493.PartB2.CanonicalTower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.CanonicalTower Dual2493.PartB2.InterfaceLaws

universe u

section CarryNineAllParams

variable {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy} {base : AltSeq P}

/-- 任意参数九段规则均满足三段下界 `MinThree`。 -/
theorem carry_minThree_param (p : CarryNineParams) : MinThree (carryNineRule p) := by
  intro A _ k xs past i j sc h
  exact (carryNine_seeded p k xs past i j (by simp [h])).1

/-- 默认参数九段规则满足三段下界 `MinThree`。 -/
theorem carry_minThree : MinThree (carryNineRule CarryNineParams.default) :=
  carry_minThree_param CarryNineParams.default

private theorem class_zero_param {A : Type u} [LinearOrder A] {p : CarryNineParams}
    {xs : List (Seg A)} {past : List Nat} {i j : Nat}
    (h : carryClass p xs past i j = some 0) :
    ∃ s, carrySeed? p xs (carryStart p i) = some s ∧
      ((p.timing = .coreBroken ∧ j = s + 9 ∧ (Center.window? xs s j).isSome = true) ∨
       (p.timing = .seeded ∧ j = s + 3) ∨
       (p.timing = .coreBroken ∧ j < s + 9 ∧
         ∃ (z : Center A) (v : Seg A),
           Center.window? xs s j = some z ∧ xs[j]? = some v ∧ ¬ z.extendsWith v)) := by
  unfold carryClass at h
  cases hs : carrySeed? p xs (carryStart p i) with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s, rfl, ?_⟩
    simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · contradiction
    · split at h
      · rename_i hcap
        split at h
        · contradiction
        · rename_i hjne
          split at h
          · simp at h
          · split at h
            · contradiction
            · rename_i htim
              have hcb : p.timing = .coreBroken := by
                cases ht : p.timing with
                | seeded => simp [ht] at htim
                | coreBroken => rfl
              have hjeq : j = s + 9 := by
                simpa using hjne
              have hwin : (Center.window? xs s (s + 9)).isSome = true :=
                (Bool.and_eq_true_iff.mp hcap).2
              exact Or.inl ⟨hcb, hjeq, hjeq ▸ hwin⟩
      · split at h
        · simp at h
        · split at h
          · contradiction
          · cases htim : p.timing with
            | seeded =>
              simp only [htim] at h
              split at h
              · rename_i hj3
                exact Or.inr (Or.inl ⟨rfl, beq_iff_eq.mp hj3⟩)
              · contradiction
            | coreBroken =>
              simp only [htim] at h
              cases hw : Center.window? xs s j with
              | none => simp [hw] at h
              | some z =>
                cases hv : xs[j]? with
                | none => simp [hw, hv] at h
                | some v =>
                  simp only [hw, hv] at h
                  split at h
                  · rename_i hnot
                    exact Or.inr (Or.inr ⟨rfl, by omega, z, v, rfl, rfl, of_decide_eq_true hnot⟩)
                  · contradiction

private theorem zero_unique_param {A : Type u} [LinearOrder A] {p : CarryNineParams}
    {xs : List (Seg A)} {past : List Nat} {i j l : Nat}
    (a : carryClass p xs past i j = some 0) (b : carryClass p xs past i l = some 0) : j = l := by
  wlog le : j ≤ l generalizing j l
  · exact (this b a (by omega)).symm
  by_contra ne
  obtain ⟨s, hs, h⟩ := class_zero_param a
  obtain ⟨q, hq, t⟩ := class_zero_param b
  rw [hs] at hq
  cases hq
  rcases h with ⟨ht1, hj, _⟩ | ⟨ht1, hj⟩ | ⟨ht1, hj, z, v, hz, hv, notext⟩
  · rcases t with ⟨_, hl, _⟩ | ⟨ht2, _⟩ | ⟨_, hl, _⟩
    · omega
    · rw [ht1] at ht2; contradiction
    · omega
  · rcases t with ⟨ht2, _, _⟩ | ⟨_, hl⟩ | ⟨ht2, _, _⟩
    · rw [ht1] at ht2; contradiction
    · omega
    · rw [ht1] at ht2; contradiction
  · rcases t with ⟨_, hl, hwin⟩ | ⟨ht2, _⟩ | ⟨_, hl, z', _, hw, _, _⟩
    · obtain ⟨z', hw⟩ := Option.isSome_iff_exists.mp hwin
      exact notext (before_longer hz hw (by omega) hv)
    · rw [ht1] at ht2; contradiction
    · exact notext (before_longer hz hw (by omega) hv)

private theorem score_info_param {A : Type u} [LinearOrder A] {p : CarryNineParams}
    {xs : List (Seg A)} {past : List Nat} {i j sc : Nat}
    (h : carryScore p xs past i j = some sc) :
    (carryClass p xs past i j = some 0 ∧ sc = 0) ∨
    (carryClass p xs past i j = some 1 ∧
      (sc = 1 ∨ (sc = 2 ∧ ∀ t < j, carryClass p xs past i t ≠ some 1))) := by
  unfold carryScore at h
  cases hc : carryClass p xs past i j with
  | none => simp [hc] at h
  | some cls =>
    cases cls with
    | zero =>
      simp [hc] at h
      exact Or.inl ⟨rfl, h.symm⟩
    | succ n =>
      cases n with
      | zero =>
        simp only [hc] at h
        right; refine ⟨rfl, ?_⟩
        split at h
        · left; simpa using h.symm
        · right; refine ⟨by simpa using h.symm, fun t ht hct => ?_⟩
          rename_i hno
          exact hno (List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, beq_iff_eq.mpr hct⟩)
      | succ _ => simp [hc] at h

private theorem upgraded_score_param {A : Type u} [LinearOrder A] {p : CarryNineParams}
    {xs : List (Seg A)} {past : List Nat} {i j : Nat}
    (h : carryClass p xs past i j = some 1) :
    ∃ t, t ≤ j ∧ carryClass p xs past i t = some 1 ∧ carryScore p xs past i t = some 2 := by
  classical
  let S := fun t => carryClass p xs past i t = some 1
  have ex : ∃ t, S t := ⟨j, h⟩
  let t := Nat.find ex
  have ht : carryClass p xs past i t = some 1 := Nat.find_spec ex
  have no : ∀ l < t, ¬ S l := fun l hl => Nat.find_min ex hl
  refine ⟨t, Nat.find_min' ex h, ht, ?_⟩
  simp only [carryScore, ht]
  have fail : ((List.range t).any fun l => carryClass p xs past i l == some 1) = false := by
    simpa [S] using no
  rw [fail]
  rfl

/-- 任意参数九段规则均满足规则级确定性 `DeterministicRule`。 -/
theorem carry_det_param (p : CarryNineParams) : DeterministicRule (carryNineRule p) := by
  intro A _ k xs past i
  apply det_at
  intro j l h g
  obtain ⟨a, ha, ij, bj, maxj⟩ := pref_info _ h
  obtain ⟨b, hb, il, bl, maxl⟩ := pref_info _ g
  have mj := ranked_mem (carryNineRule p) ij bj ha
  have ml := ranked_mem (carryNineRule p) il bl hb
  have same : a = b := Nat.le_antisymm (maxl _ mj) (maxj _ ml)
  subst b
  change carryScore p xs past i j = some a at ha
  change carryScore p xs past i l = some a at hb
  rcases score_info_param ha with ⟨cj, rfl⟩ | ⟨cj, aa⟩
  · rcases score_info_param hb with ⟨cl, _⟩ | ⟨_, h'⟩
    · exact zero_unique_param cj cl
    · omega
  · rcases score_info_param hb with ⟨_, h0⟩ | ⟨cl, bb⟩
    · omega
    · rcases aa with rfl | ⟨rfl, nj⟩
      · obtain ⟨t, _, ct, st⟩ := upgraded_score_param cj
        have ⟨it, bt⟩ := carryNine_contracts p k xs past i t (by simp [carryNineRule, st])
        have h2 : (t, 2) ∈ (carryNineRule p).ends k xs past i :=
          ranked_mem (carryNineRule p) it bt st
        exact False.elim (by have := maxj _ h2; omega)
      · rcases bb with bad | ⟨_, nl⟩
        · omega
        · by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hj | hl
          · exact nl _ hj cj
          · exact nj _ hl cl

/-- 默认参数九段规则满足规则级确定性 `DeterministicRule`。 -/
theorem carry_det : DeterministicRule (carryNineRule CarryNineParams.default) :=
  carry_det_param CarryNineParams.default

end CarryNineAllParams

section RulesExistenceAndClosedSpecs

variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

/-- 切点唯一性立即提升为主干 `LocalCanonicalDecomp` 子类型对象相等。 -/
theorem localCanonical_exists_eq_of_unique (h : LocalCanonicalUnique r dir base) :
    ∃ a : LocalCanonicalDecomp r dir base, ∀ b : LocalCanonicalDecomp r dir base, a = b := by
  obtain ⟨a, huniq⟩ := h
  exact ⟨a, fun b => localCanonicalDecomp_eq_of_sameCuts (huniq b)⟩

/-- 任意参数的九段规则在任意有限交替段列上存在切点唯一的主干局部规范塔。 -/
theorem localCanonical_carry_param_unique (p : CarryNineParams) :
    LocalCanonicalUnique (carryNineRule p) dir base :=
  localCanonical_exists_unique (carry_det_param p) (carry_minThree_param p (A := P))

/-- 默认九段规则在任意有限交替段列上存在切点唯一的主干局部规范塔。 -/
theorem localCanonical_carry_default_unique :
    LocalCanonicalUnique (carryNineRule CarryNineParams.default) dir base :=
  localCanonical_carry_param_unique CarryNineParams.default

/-- 无上限规则在任意 `Type 0` 有限交替段列上存在切点唯一的主干局部规范塔。 -/
theorem localCanonical_nocap_unique {A : Type} [LinearOrder A] {b : AltSeq A} :
    LocalCanonicalUnique noCapRule dir b :=
  localCanonical_exists_unique nocap_det (nocap_minThree (A := A))

/-- 委托子规则满足确定性与三段下界时，任意目标深度的同级别规则存在切点唯一的主干局部规范塔。 -/
theorem localCanonical_sameLevel_unique (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub) :
    LocalCanonicalUnique (sameLevelRule d sub) dir base :=
  localCanonical_exists_unique (sameLevel_det d sub hd) (sameLevel_minThree d sub hm (A := P))

/-- 目标深度 0 的同级别规则不调用子规则，对任意子规则无条件存在切点唯一的主干局部规范塔。 -/
theorem localCanonical_sameLevel_zero_unique (sub : BlockRule.{u}) :
    LocalCanonicalUnique (sameLevelRule 0 sub) dir base :=
  localCanonical_exists_unique (sameLevel_zero_det sub) (sameLevel_zero_minThree sub (A := P))

/-- 以任意参数九段规则为委托的任意目标深度同级别规则，存在切点唯一的主干局部规范塔。 -/
theorem localCanonical_sameLevel_carry_param_unique (d : Nat) (p : CarryNineParams) :
    LocalCanonicalUnique (sameLevelRule d (carryNineRule p)) dir base :=
  localCanonical_sameLevel_unique d (carryNineRule p) (carry_det_param p) (carry_minThree_param p)

/-- 以默认九段规则为委托的任意目标深度同级别规则，存在切点唯一的主干局部规范塔。 -/
theorem localCanonical_sameLevel_carry_default_unique (d : Nat) :
    LocalCanonicalUnique (sameLevelRule d (carryNineRule CarryNineParams.default)) dir base :=
  localCanonical_sameLevel_carry_param_unique d CarryNineParams.default

/-- 以无上限规则为委托的任意目标深度同级别规则，在 `Type 0` 上存在切点唯一的主干局部规范塔。 -/
theorem localCanonical_sameLevel_nocap_unique {A : Type} [LinearOrder A] {b : AltSeq A} (d : Nat) :
    LocalCanonicalUnique (sameLevelRule d noCapRule) dir b :=
  localCanonical_sameLevel_unique d noCapRule nocap_det nocap_minThree

/-- 任意参数九段规则：底层有限交替段列上的主干局部规范塔存在且对象相等。 -/
theorem localCanonical_carry_param_eq (p : CarryNineParams) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir base,
      ∀ b : LocalCanonicalDecomp (carryNineRule p) dir base, a = b :=
  localCanonical_exists_eq_of_unique (localCanonical_carry_param_unique p)

/-- 无上限规则（`Type 0`）：底层有限交替段列上的主干局部规范塔存在且对象相等。 -/
theorem localCanonical_nocap_eq {A : Type} [LinearOrder A] {b : AltSeq A} :
    ∃ a : LocalCanonicalDecomp noCapRule dir b,
      ∀ c : LocalCanonicalDecomp noCapRule dir b, a = c :=
  localCanonical_exists_eq_of_unique (localCanonical_nocap_unique (dir := dir) (b := b))

/-- 目标深度 0 同级别规则对任意子规则：底层有限交替段列上的主干局部规范塔存在且对象相等。 -/
theorem localCanonical_sameLevel_zero_eq (sub : BlockRule.{u}) :
    ∃ a : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base,
      ∀ b : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base, a = b :=
  localCanonical_exists_eq_of_unique (localCanonical_sameLevel_zero_unique sub)

/-- 委托任意参数九段规则的同级别规则：底层有限交替段列上的主干局部规范塔存在且对象相等。 -/
theorem localCanonical_sameLevel_carry_param_eq (d : Nat) (p : CarryNineParams) :
    ∃ a : LocalCanonicalDecomp (sameLevelRule d (carryNineRule p)) dir base,
      ∀ b : LocalCanonicalDecomp (sameLevelRule d (carryNineRule p)) dir base, a = b :=
  localCanonical_exists_eq_of_unique (localCanonical_sameLevel_carry_param_unique d p)

/-- 委托无上限规则的同级别规则（`Type 0`）：底层有限交替段列上的主干局部规范塔存在且对象相等。 -/
theorem localCanonical_sameLevel_nocap_eq {A : Type} [LinearOrder A] {b : AltSeq A} (d : Nat) :
    ∃ a : LocalCanonicalDecomp (sameLevelRule d noCapRule) dir b,
      ∀ c : LocalCanonicalDecomp (sameLevelRule d noCapRule) dir b, a = c :=
  localCanonical_exists_eq_of_unique (localCanonical_sameLevel_nocap_unique (dir := dir) (b := b) d)

/-- 任意参数九段规则对任意历史抽取器满足主干 `CanonicalUniqueSpec`。 -/
theorem canonicalUniqueSpec_carry_param (p : CarryNineParams) (extract : History P → AltSeq P) :
    CanonicalUniqueSpec (carryNineRule p) dir extract :=
  canonicalUniqueSpec_of_det_minThree extract (carry_det_param p) (carry_minThree_param p)

/-- 默认九段规则对任意历史抽取器满足主干 `CanonicalUniqueSpec`。 -/
theorem canonicalUniqueSpec_carry_default (extract : History P → AltSeq P) :
    CanonicalUniqueSpec (carryNineRule CarryNineParams.default) dir extract :=
  canonicalUniqueSpec_carry_param CarryNineParams.default extract

/-- 无上限规则（`Type 0`）对任意历史抽取器满足主干 `CanonicalUniqueSpec`。 -/
theorem canonicalUniqueSpec_nocap {A : Type} [LinearOrder A] (extract : History A → AltSeq A) :
    CanonicalUniqueSpec noCapRule dir extract :=
  canonicalUniqueSpec_of_det_minThree extract nocap_det nocap_minThree

/-- 委托子规则满足确定性与三段下界时，同级别规则满足主干 `CanonicalUniqueSpec`。 -/
theorem canonicalUniqueSpec_sameLevel (extract : History P → AltSeq P) (d : Nat)
    (sub : BlockRule.{u}) (hd : DeterministicRule sub) (hm : MinThree sub) :
    CanonicalUniqueSpec (sameLevelRule d sub) dir extract :=
  canonicalUniqueSpec_of_det_minThree extract (sameLevel_det d sub hd) (sameLevel_minThree d sub hm)

/-- 目标深度 0 的同级别规则对任意子规则满足主干 `CanonicalUniqueSpec`。 -/
theorem canonicalUniqueSpec_sameLevel_zero (extract : History P → AltSeq P)
    (sub : BlockRule.{u}) :
    CanonicalUniqueSpec (sameLevelRule 0 sub) dir extract :=
  canonicalUniqueSpec_of_det_minThree extract (sameLevel_zero_det sub) (sameLevel_zero_minThree sub)

/-- 以任意参数九段规则为委托的同级别规则满足主干 `CanonicalUniqueSpec`。 -/
theorem canonicalUniqueSpec_sameLevel_carry_param (d : Nat) (p : CarryNineParams)
    (extract : History P → AltSeq P) :
    CanonicalUniqueSpec (sameLevelRule d (carryNineRule p)) dir extract :=
  canonicalUniqueSpec_sameLevel extract d (carryNineRule p) (carry_det_param p) (carry_minThree_param p)

/-- 以默认九段规则为委托的同级别规则满足主干 `CanonicalUniqueSpec`。 -/
theorem canonicalUniqueSpec_sameLevel_carry_default (extract : History P → AltSeq P) (d : Nat) :
    CanonicalUniqueSpec (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract :=
  canonicalUniqueSpec_sameLevel_carry_param d CarryNineParams.default extract

/-- 以无上限规则为委托的同级别规则（`Type 0`）满足主干 `CanonicalUniqueSpec`。 -/
theorem canonicalUniqueSpec_sameLevel_nocap {A : Type} [LinearOrder A]
    (extract : History A → AltSeq A) (d : Nat) :
    CanonicalUniqueSpec (sameLevelRule d noCapRule) dir extract :=
  canonicalUniqueSpec_sameLevel extract d noCapRule nocap_det nocap_minThree

/-- 通用闭环定理：由主干 `CanonicalUniqueSpec` 与 `InterfaceLaws` 消去前件，
对任意历史得到唯一 `LocalCanonicalDecomp` 且子类型对象相等。 -/
theorem closed_unique_from_spec {rule : BlockRule.{u}} {extract : History P → AltSeq P}
    (hspec : CanonicalUniqueSpec rule dir extract) (hlaws : InterfaceLaws rule) (h : History P) :
    ∃ a : LocalCanonicalDecomp rule dir (extract h),
      ∀ b : LocalCanonicalDecomp rule dir (extract h), a = b := by
  obtain ⟨a, huniq⟩ := hspec hlaws h
  exact ⟨a, fun b => localCanonicalDecomp_eq_of_sameCuts (huniq b)⟩

/-- 闭环定理（任意参数九段规则）：经主干规格与已证接口律，无前件取出唯一规范塔且对象相等。 -/
theorem closed_unique_carry (p : CarryNineParams) (extract : History P → AltSeq P)
    (h : History P) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir (extract h),
      ∀ b : LocalCanonicalDecomp (carryNineRule p) dir (extract h), a = b :=
  closed_unique_from_spec (canonicalUniqueSpec_carry_param p extract) (carryNine_interfaceLaws p) h

/-- 闭环定理（无上限规则，`Type 0`）：经主干规格与已证接口律，无前件取出唯一规范塔且对象相等。 -/
theorem closed_unique_nocap {A : Type} [LinearOrder A]
    (extract : History A → AltSeq A) (h : History A) :
    ∃ a : LocalCanonicalDecomp noCapRule dir (extract h),
      ∀ b : LocalCanonicalDecomp noCapRule dir (extract h), a = b :=
  closed_unique_from_spec (canonicalUniqueSpec_nocap extract) nocap_interfaceLaws h

/-- 闭环定理（委托任意参数九段规则的同级别规则）：无前件取出唯一规范塔且对象相等。 -/
theorem closed_unique_sameLevel_carry (d : Nat) (p : CarryNineParams)
    (extract : History P → AltSeq P) (h : History P) :
    ∃ a : LocalCanonicalDecomp (sameLevelRule d (carryNineRule p)) dir (extract h),
      ∀ b : LocalCanonicalDecomp (sameLevelRule d (carryNineRule p)) dir (extract h), a = b :=
  closed_unique_from_spec (canonicalUniqueSpec_sameLevel_carry_param d p extract)
    (sameLevel_carry_interfaceLaws d p) h

/-- 闭环定理（委托无上限规则的同级别规则，`Type 0`）：无前件取出唯一规范塔且对象相等。 -/
theorem closed_unique_sameLevel_nocap {A : Type} [LinearOrder A]
    (d : Nat) (extract : History A → AltSeq A) (h : History A) :
    ∃ a : LocalCanonicalDecomp (sameLevelRule d noCapRule) dir (extract h),
      ∀ b : LocalCanonicalDecomp (sameLevelRule d noCapRule) dir (extract h), a = b :=
  closed_unique_from_spec (canonicalUniqueSpec_sameLevel_nocap extract d)
    (sameLevel_nocap_interfaceLaws d) h

/-- 闭环定理（目标深度 0 同级别规则对任意子规则）：无前件取出唯一规范塔且对象相等。 -/
theorem closed_unique_sameLevel_zero (sub : BlockRule.{u}) (extract : History P → AltSeq P)
    (h : History P) :
    ∃ a : LocalCanonicalDecomp (sameLevelRule 0 sub) dir (extract h),
      ∀ b : LocalCanonicalDecomp (sameLevelRule 0 sub) dir (extract h), a = b :=
  closed_unique_from_spec (canonicalUniqueSpec_sameLevel_zero extract sub)
    (sameLevel_zero_interfaceLaws sub) h

end RulesExistenceAndClosedSpecs

section ExhaustionAndEmptyBase

variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

/-- 塔顶起点 0 穷尽：塔顶层自起点 0 起不再成块。 -/
def TopZeroExhaust (t : LevelTower r dir base) : Prop :=
  match t.stages? with
  | none => False
  | some (levels, top) => r.ends levels.length top.items [] 0 = []

/-- 逐层尾部穷尽与塔顶起点 0 穷尽：每个已完成层自末切点起不再成块，且塔顶自起点 0 起不再成块。 -/
def LayerExhaustive (t : LevelTower r dir base) : Prop :=
  match t.stages? with
  | none => False
  | some (levels, top) =>
    (∀ entry ∈ levels.zipIdx,
      match entry.1.2.reverse with
      | [] => False
      | last :: past => r.ends entry.2 entry.1.1.items past last = []) ∧
    r.ends levels.length top.items [] 0 = []

/-- 通过 `DeterministicBlocks` 的切点行自末切点起无合法块尾。 -/
theorem last_ends_empty_of_deterministicBlocks {k : Nat} {xs : List (Seg P)} {marks : List Nat}
    (h : DeterministicBlocks r k xs marks = true) :
    match marks.reverse with
    | [] => False
    | last :: past => r.ends k xs past last = [] := by
  obtain ⟨tail, rfl, w⟩ := blocks_walk r k xs h
  have hrev : ∀ (pre : List Nat) (i : Nat) (tl : List Nat),
      Walk r k xs pre.reverse i tl →
      match (pre ++ i :: tl).reverse with
      | [] => False
      | last :: past => r.ends k xs past last = [] := by
    intro pre i tl hw
    induction tl generalizing pre i with
    | nil =>
      cases hw with
      | stop he => simpa [List.reverse_append] using he
    | cons j js ih =>
      cases hw with
      | step _ ht =>
        have hstep := ih (pre ++ [i]) j (by simpa using ht)
        simpa [List.append_assoc] using hstep
  exact hrev [] 0 tail w

/-- 主干 `IsLocalCanonical` 蕴含逐层尾部穷尽与塔顶起点 0 穷尽。 -/
theorem layerExhaustive_of_localCanonical (t : LevelTower r dir base)
    (h : IsLocalCanonical t = true) : LayerExhaustive t := by
  unfold IsLocalCanonical at h
  unfold LayerExhaustive
  cases hs : t.stages? with
  | none => simp [hs] at h
  | some pair =>
    obtain ⟨levels, top⟩ := pair
    rw [hs] at h
    obtain ⟨hrows, htop⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨?_, by simpa using htop⟩
    intro entry hmem
    have hdet := List.all_eq_true.mp hrows entry hmem
    exact last_ends_empty_of_deterministicBlocks hdet

/-- 逐层尾部穷尽蕴含塔顶起点 0 穷尽。 -/
theorem topZeroExhaust_of_layerExhaustive (t : LevelTower r dir base)
    (h : LayerExhaustive t) : TopZeroExhaust t := by
  unfold LayerExhaustive at h
  unfold TopZeroExhaust
  cases hs : t.stages? with
  | none => simp [hs] at h
  | some pair =>
    rw [hs] at h
    exact h.2

/-- 主干 `IsLocalCanonical` 蕴含塔顶起点 0 穷尽。 -/
theorem topZeroExhaust_of_localCanonical (t : LevelTower r dir base)
    (h : IsLocalCanonical t = true) : TopZeroExhaust t :=
  topZeroExhaust_of_layerExhaustive t (layerExhaustive_of_localCanonical t h)

/-- 若规则满足接口律与主干 `CanonicalUniqueSpec`，且某历史抽取的底层段列从起点 0 起有合法块尾，
则该历史对应的唯一局部规范塔必非空。 -/
theorem localCanonical_unique_nonempty_of_ends {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extract : History P → AltSeq P}
    (hspec : CanonicalUniqueSpec rule dir extract)
    (hlaws : InterfaceLaws rule) (h0 : History P)
    (hnonempty : rule.ends 0 (extract h0).items [] 0 ≠ []) :
    ∃ a : LocalCanonicalDecomp rule dir (extract h0),
      a.val.cuts ≠ [] ∧ ∀ b : LocalCanonicalDecomp rule dir (extract h0), a.val.sameCuts b.val := by
  obtain ⟨a, huniq⟩ := hspec hlaws h0
  refine ⟨a, ?_, huniq⟩
  intro hc
  have heq : a.val = emptyTower rule dir (extract h0) := levelTower_eq_of_sameCuts hc
  have htz : IsLocalCanonical (emptyTower rule dir (extract h0)) = true := heq ▸ a.property.2
  have hprog := topZeroExhaust_of_localCanonical _ htz
  unfold TopZeroExhaust emptyTower LevelTower.stages? LevelTower.cuts at hprog
  simp only [List.map_nil, realize, List.length_nil, Stage.bottom] at hprog
  exact hnonempty hprog

/-- 长度为 0 的空交替段列。 -/
def emptyBase : AltSeq Nat := ⟨[], by simp⟩

/-- 恒返回空底列的退化历史抽取器。 -/
def extractEmpty : History Nat → AltSeq Nat := fun _ => emptyBase

/-- 边界说明：在空底列上，任何塔均满足 `cuts = []`，且与主干 `IsLocalCanonical = true` 等价。 -/
theorem emptyCuts_iff_localCanonical_on_emptyBase (r : BlockRule.{0}) (dir : CoarseDirPolicy)
    (t : LevelTower r dir emptyBase) :
    t.cuts = [] ↔ IsLocalCanonical t = true := by
  have hcuts : t.cuts = [] := by
    cases hrows : t.partition.rows with
    | nil => simp [LevelTower.cuts, hrows]
    | cons row rest =>
      exfalso
      have hreal := t.realized
      simp only [hrows, List.map_cons, realize] at hreal
      cases ha : (Stage.bottom emptyBase).ascend dir row.marks with
      | none => simp [ha] at hreal
      | some p =>
        obtain ⟨lc, up⟩ := p
        unfold Stage.ascend at ha
        split at ha
        · contradiction
        · rename_i hgood
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
            Bool.not_eq_false] at hgood
          have hsub : ∀ j ∈ row.marks, j ∈ (Stage.bottom emptyBase).raw := fun j hj =>
            by simpa using List.all_eq_true.mp hgood.2 j hj
          have hraw : (Stage.bottom emptyBase).raw = [0] := rfl
          cases hm : row.marks with
          | nil => simp [hm] at hgood
          | cons a tl =>
            cases tl with
            | nil => simp [hm] at hgood
            | cons b tl2 =>
              have ha0 : a = 0 := by simpa [hraw] using hsub a (by simp [hm])
              have hb0 : b = 0 := by simpa [hraw] using hsub b (by simp [hm])
              have hch := row.increasing
              rw [hm] at hch
              have hab : a < b := (List.isChain_cons_cons.mp hch).1
              omega
  have hempty_ends : r.ends 0 emptyBase.items [] 0 = [] := by
    by_contra hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨h1, h2, _⟩ := mem_ends r 0 emptyBase.items hm
    simp [emptyBase] at h2
    omega
  constructor
  · intro _
    have heq : t = emptyTower r dir emptyBase := levelTower_eq_of_sameCuts hcuts
    rw [heq]
    simp [emptyTower, IsLocalCanonical, LevelTower.stages?, LevelTower.cuts, realize,
      Stage.bottom, hempty_ends]
  · intro _; exact hcuts

end ExhaustionAndEmptyBase

section ScopeBoundariesAndLiveness

/-- 由自然数价位折线生成段列。 -/
def prices (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    let mn := min a b
    let mx := max a b
    have hle : mn ≤ mx := (min_le_left _ _).trans (le_max_left _ _)
    ⟨if a < b then .up else .down,
     ⟨mn, mx, hle⟩,
     ⟨i, i + 1, by omega⟩,
     a, b,
     ⟨min_le_left a b, le_max_left a b⟩,
     ⟨min_le_right a b, le_max_right a b⟩,
     by
       by_cases h : a < b
       · simp [h, Nat.le_of_lt h]
       · simp [h, Nat.le_of_not_lt h]⟩

/-- 正例输入 `bPos`（6 段）：三条现行规则自起点 0 均有合法块尾。 -/
def bPos : AltSeq Nat := ⟨prices [0, 2, 0, 1, 0, 3, 2], by decide +kernel⟩

/-- 恒返回 `bPos` 的常值历史抽取器。 -/
abbrev extractPos : History Nat → AltSeq Nat := fun _ => bPos

/-- 6 段严格交替共端输入，用于同级别目标层活跃见证。 -/
def b6 : AltSeq Nat := ⟨prices [0, 2, 0, 2, 0, 2, 0], by decide +kernel⟩

/-- 8 段严格交替共端输入，用于九段 `mayIncludeFirst` 活跃见证。 -/
def bNonPref : AltSeq Nat := ⟨prices [0, 4, 2, 5, 3, 6, 5, 7, 5], by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 默认九段规则在 `bPos` 上自起点 0 有合法块尾。 -/
theorem bPos_ends_nonempty_carry :
    (carryNineRule CarryNineParams.default).ends 0 bPos.items [] 0 ≠ [] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 无上限规则在 `bPos` 上自起点 0 有合法块尾。 -/
theorem bPos_ends_nonempty_nocap :
    noCapRule.ends 0 bPos.items [] 0 ≠ [] := by
  decide +kernel

/-- 目标深度 0 的同级别规则对任意子规则在 `bPos` 上自起点 0 有合法块尾。 -/
theorem bPos_ends_nonempty_sameLevel0 (sub : BlockRule.{0}) :
    (sameLevelRule 0 sub).ends 0 bPos.items [] 0 ≠ [] := by
  have h : (sameLevelRule 0 noCapRule).ends 0 bPos.items [] 0 ≠ [] := by decide +kernel
  have heq : (sameLevelRule 0 sub).ends 0 bPos.items [] 0 =
      (sameLevelRule 0 noCapRule).ends 0 bPos.items [] 0 := by
    simp [BlockRule.ends, sameLevelRule]
  rw [heq]; exact h

/-- 规格边界见证一用规则：1 段即合法，故意违背接口律的 `seeded` 三段成核条款。 -/
def badNoLawsRule : BlockRule.{0} where
  rank _ xs _ i j := if i < j && j ≤ xs.length then some 0 else none
  confirmed _ _ _ _ _ := false

/-- `badNoLawsRule` 不满足 `InterfaceLaws`。 -/
theorem badNoLawsRule_not_interfaceLaws : ¬ InterfaceLaws badNoLawsRule := by
  intro hlaws
  have hcheck := hlaws 0 bPos.items bPos.items ⟨id, fun _ _ => Iff.rfl⟩ [] 0 1
  have hfalse : checkStageInterfaceLaws badNoLawsRule 0 bPos.items bPos.items
      ⟨id, fun _ _ => Iff.rfl⟩ [] 0 1 = false := by decide +kernel
  rw [hfalse] at hcheck
  contradiction

/-- 新规格边界见证一：主干 `CanonicalUniqueSpec` 仍带 `InterfaceLaws` 前件，
因此违反接口律的 `badNoLawsRule` 对任意方向策略和任意历史抽取器都因前件为假而空真满足该规格。 -/
theorem canonicalUniqueSpec_vacuous_on_badRule (dir : CoarseDirPolicy)
    (extract : History Nat → AltSeq Nat) :
    CanonicalUniqueSpec badNoLawsRule dir extract :=
  fun h => False.elim (badNoLawsRule_not_interfaceLaws h)

/-- 规格边界见证二用规则：合法但不对任何候选评分或确认的静默规则（宇宙多态）。 -/
def silentRule : BlockRule.{u} where
  rank _ _ _ _ _ := none
  confirmed _ _ _ _ _ := false

/-- `silentRule` 满足全部五项接口律。 -/
theorem silentRule_interfaceLaws : InterfaceLaws (silentRule.{u}) := by
  intro A B _ _ k xs ys f past i j
  simp [checkStageInterfaceLaws, silentRule]

/-- 新规格边界见证二：满足五项接口律的 `silentRule` 在任意线序价格类型的任意有限交替段列上，
仅产生切点恒为空的唯一主干局部规范塔。 -/
theorem silentRule_unique_empty_tower {A : Type u} [LinearOrder A]
    (dir : CoarseDirPolicy) (b : AltSeq A) :
    ∃ a : LocalCanonicalDecomp (silentRule.{u}) dir b,
      a.val.cuts = [] ∧ ∀ z : LocalCanonicalDecomp (silentRule.{u}) dir b, a = z := by
  let t := emptyTower (silentRule.{u}) dir b
  have hz : IsLocalCanonical t = true := by
    simp [t, emptyTower, IsLocalCanonical, LevelTower.stages?, LevelTower.cuts, realize,
      BlockRule.ends, silentRule]
  let a : LocalCanonicalDecomp (silentRule.{u}) dir b := ⟨t, validDecomp_emptyTower _ _ _, hz⟩
  exact ⟨a, rfl, fun z => localCanonicalDecomp_eq_of_sameCuts (sameCuts_of_localCanonical _ _ hz z.property.2)⟩

/-- `silentRule` 同时满足主干 `CanonicalUniqueSpec`（说明该规格不保证非空，不能单独验收规则质量）。 -/
theorem silentRule_canonicalUniqueSpec {A : Type u} [LinearOrder A]
    (dir : CoarseDirPolicy) (extract : History A → AltSeq A) :
    CanonicalUniqueSpec (silentRule.{u}) dir extract := by
  intro _laws h
  obtain ⟨a, _, huniq⟩ := silentRule_unique_empty_tower dir (extract h)
  exact ⟨a, fun b => congrArg (fun x => x.val.cuts) (huniq b)⟩

/-- 活跃见证谓词：候选在给定段列起点 0 处同时有评分且已确认。 -/
def positiveCandidate (r : BlockRule.{0}) (k : Nat) (xs : List (Seg Nat)) (j : Nat) : Bool :=
  (r.rank k xs [] 0 j).isSome && r.confirmed k xs [] 0 j

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- 九段规则全部八组参数均存在同时有评分且已确认的候选（接口律非空真）。 -/
theorem carry_live (t : TimingPolicy) (e : EntryPolicy) (s : Bool) :
    (if e == .requireEntry then
      positiveCandidate (carryNineRule ⟨t, .afterNine, e, s⟩) 0 (prices [5, 0, 4, 2, 5, 3, 6, 5, 7, 5]) 9
    else
      positiveCandidate (carryNineRule ⟨t, .afterNine, e, s⟩) 0 bNonPref.items 8) = true := by
  cases t <;> cases e <;> cases s <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- 无上限规则在 `bPos` 上存在同时有评分且已确认的候选（接口律非空真）。 -/
theorem nocap_live : positiveCandidate noCapRule 0 bPos.items 5 = true := by
  decide +kernel

/-- 同级别规则对任意目标深度与任意子规则，在目标层存在同时有评分且已确认的候选（接口律非空真）。 -/
theorem same_target_live (d : Nat) (sub : BlockRule.{0}) :
    positiveCandidate (sameLevelRule d sub) d b6.items 3 = true := by
  simp [positiveCandidate, sameLevelRule]
  decide +kernel

end ScopeBoundariesAndLiveness

end Dual2493.PartB2.CanonicalTower
