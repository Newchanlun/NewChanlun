import ChanExplore.LowerBound

namespace PreTower.Existence

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Path
open PreTower PreTower.TopZero PreTower.Laws PreTower.LowerBound

universe u
variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

/-! ## 第一部分：任意 CarryNineParams 的确定性、三段下界与新规范存在唯一性 -/

section CarryNineAllParams

theorem carry_minThree_param (p : CarryNineParams) : MinThree (carryNineRule p) := by
  intro A _ k xs past i j sc h
  exact (carryNine_seeded p k xs past i j (by simp [h])).1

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
          · rename_i hltcap
            cases htim : p.timing with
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

theorem z4_carry_param_all (p : CarryNineParams) :
    TopZeroUnique (carryNineRule p) dir base :=
  z3 (carry_det_param p) (carry_minThree_param p (A := P))

theorem z4_sameLevel_carry_param_all (d : Nat) (p : CarryNineParams) :
    TopZeroUnique (sameLevelRule d (carryNineRule p)) dir base :=
  z3 (sameLevel_det d _ (carry_det_param p)) (sameLevel_minThree d _ (carry_minThree_param p) (A := P))

end CarryNineAllParams

/-! ## 第二部分：补齐两条顶层口径的存在性反例与恢复见证 -/

section Witnesses

/-- 推广 `Rules.missing_S`：对任意子规则 `sub`，`sameLevelRule 0 sub` 在 `bS` 上无旧规范塔。 -/
theorem missing_S_any (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 0 sub) dir bS) := by
  have heq0 : (sameLevelRule 0 sub).ends 0 bS.items [] 0 = (sameLevelRule 0 noCapRule).ends 0 bS.items [] 0 := by
    simp [BlockRule.ends, sameLevelRule]
  have heq1 : (sameLevelRule 0 sub).ends 0 bS.items [] 1 = (sameLevelRule 0 noCapRule).ends 0 bS.items [] 1 := by
    simp [BlockRule.ends, sameLevelRule]
  exact badTop_empty (i := 1) ⟨heq0.trans (by decide +kernel), by decide +kernel, by rw [heq1]; decide +kernel⟩ dir

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 对任意目标深度 `d + 1 ≥ 1`，`sameLevelRule (d + 1) D` 在 `bC` 上旧无塔、新规范唯一塔为空塔 `[]`。 -/
theorem sameLevel_succ_empty_carry (d : Nat) (dir : CoarseDirPolicy) :
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule (d + 1) D) dir bC) ∧
    ∃ a : TopZeroDecomp (sameLevelRule (d + 1) D) dir bC, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (sameLevelRule (d + 1) D) dir bC, b.val.cuts = [] := by
  have heq0 : (sameLevelRule (d + 1) D).ends 0 bC.items [] 0 = D.ends 0 bC.items [] 0 := by
    simp [BlockRule.ends, sameLevelRule]
  have heq1 : (sameLevelRule (d + 1) D).ends 0 bC.items [] 1 = D.ends 0 bC.items [] 1 := by
    simp [BlockRule.ends, sameLevelRule]
  have h0 : D.ends 0 bC.items [] 0 = [] := by decide +kernel
  have h1 : D.ends 0 bC.items [] 1 ≠ [] := by decide +kernel
  have hno : ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule (d + 1) D) dir bC) :=
    badTop_empty (i := 1) ⟨heq0.trans h0, by decide +kernel, by rw [heq1]; exact h1⟩ dir
  let a := emptyTower (sameLevelRule (d + 1) D) dir bC
  have ha0 : (sameLevelRule (d + 1) D).ends 0 bC.items [] 0 = [] := heq0.trans h0
  have hv : ValidDecomp a = true := validDecomp_emptyTower _ dir bC
  have hc : IsTopZeroCanonical a = true := by
    simp [a, emptyTower, IsTopZeroCanonical, LevelTower.stages?, LevelTower.cuts, realize, Stage.bottom, ha0]
  exact ⟨hno, ⟨a, hv, hc⟩, rfl, fun b => z2 b.val a b.property.2 hc⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 对任意目标深度 `d + 1 ≥ 1`，`sameLevelRule (d + 1) noCapRule` 在 `bN` 上旧无塔、新规范唯一塔为空塔 `[]`。 -/
theorem sameLevel_succ_empty_nocap (d : Nat) (dir : CoarseDirPolicy) :
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule (d + 1) noCapRule) dir bN) ∧
    ∃ a : TopZeroDecomp (sameLevelRule (d + 1) noCapRule) dir bN, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (sameLevelRule (d + 1) noCapRule) dir bN, b.val.cuts = [] := by
  have heq0 : (sameLevelRule (d + 1) noCapRule).ends 0 bN.items [] 0 = noCapRule.ends 0 bN.items [] 0 := by
    simp [BlockRule.ends, sameLevelRule]
  have heq1 : (sameLevelRule (d + 1) noCapRule).ends 0 bN.items [] 1 = noCapRule.ends 0 bN.items [] 1 := by
    simp [BlockRule.ends, sameLevelRule]
  have h0 : noCapRule.ends 0 bN.items [] 0 = [] := by decide +kernel
  have h1 : noCapRule.ends 0 bN.items [] 1 ≠ [] := by decide +kernel
  have hno : ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule (d + 1) noCapRule) dir bN) :=
    badTop_empty (i := 1) ⟨heq0.trans h0, by decide +kernel, by rw [heq1]; exact h1⟩ dir
  let a := emptyTower (sameLevelRule (d + 1) noCapRule) dir bN
  have ha0 : (sameLevelRule (d + 1) noCapRule).ends 0 bN.items [] 0 = [] := heq0.trans h0
  have hv : ValidDecomp a = true := validDecomp_emptyTower _ dir bN
  have hc : IsTopZeroCanonical a = true := by
    simp [a, emptyTower, IsTopZeroCanonical, LevelTower.stages?, LevelTower.cuts, realize, Stage.bottom, ha0]
  exact ⟨hno, ⟨a, hv, hc⟩, rfl, fun b => z2 b.val a b.property.2 hc⟩

/-- 目标深度 0 的同级别规则上，任何非空新规范塔必已是旧规范塔；故凡旧无塔输入，新规范塔必为空塔。 -/
theorem sameLevel0_nonempty_is_old (sub : BlockRule.{u}) (t : LevelTower (sameLevelRule 0 sub) dir base)
    (hnew : IsTopZeroCanonical t = true) (hne : t.cuts ≠ []) :
    IsLocalCanonical t = true := by
  unfold IsTopZeroCanonical at hnew
  unfold IsLocalCanonical
  cases he : t.stages? with
  | none => simp [he] at hnew
  | some pair =>
    obtain ⟨levels, top⟩ := pair
    rw [he] at hnew
    obtain ⟨hrows, _⟩ := Bool.and_eq_true_iff.mp hnew
    refine Bool.and_eq_true_iff.mpr ⟨hrows, ?_⟩
    have hpos : 0 < levels.length := by
      cases hcuts : t.cuts with
      | nil => exact False.elim (hne hcuts)
      | cons row rows =>
        unfold LevelTower.stages? at he
        rw [hcuts] at he
        simp only [realize] at he
        cases ha : (Stage.bottom base).ascend dir row with
        | none => simp [ha] at he
        | some p =>
          cases hr : realize dir p.2 rows with
          | none => simp [ha, hr] at he
          | some q =>
            simp [ha, hr] at he
            obtain ⟨rfl, _⟩ := he
            simp
    apply List.all_eq_true.mpr
    intro i _
    have hempty : (sameLevelRule 0 sub).ends levels.length top.items [] i = [] := by
      unfold BlockRule.ends
      apply List.filterMap_eq_nil_iff.mpr
      intro j _
      split
      · simp [sameLevelRule]
        intro hnil
        simp [hnil] at hpos
      · rfl
    simp [hempty]

theorem sameLevel0_no_nonempty_recovered (sub : BlockRule.{u})
    (hnoOld : ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 0 sub) dir base))
    (t : TopZeroDecomp (sameLevelRule 0 sub) dir base) : t.val.cuts = [] := by
  by_contra hne
  exact hnoOld ⟨⟨t.val, t.property.1, sameLevel0_nonempty_is_old sub t.val t.property.2 hne⟩⟩

theorem no_old_of_new_not_old (t : LevelTower r dir base)
    (hnew : IsTopZeroCanonical t = true) (hnotold : IsLocalCanonical t = false) :
    ¬ Nonempty (LocalCanonicalDecomp r dir base) := by
  rintro ⟨old⟩
  have hsame : old.val.sameCuts t := z5 old.val t old.property.2 hnew
  have heq : IsLocalCanonical old.val = IsLocalCanonical t :=
    isLocalCanonical_eq_of_sameCuts old.val t hsame
  have hold : IsLocalCanonical old.val = true := old.property.2
  rw [hold, hnotold] at heq
  contradiction

-- 旧无塔而新规范下恢复为非空塔的四条严格交替共端见证（复编并核验）
def bS1C : AltSeq Nat := ⟨prices [13,17,14,27,18,20,0,1,0,10,6,15,1,2], by decide +kernel⟩
def rowS1C : CutChain bS1C.items.length := ⟨[0,3,6,9,12], by decide +kernel, by decide +kernel, by decide +kernel⟩
def tS1C : LevelTower (sameLevelRule 1 D) .firstSegment bS1C :=
  mkOneRowTower (sameLevelRule 1 D) .firstSegment bS1C rowS1C (by decide +kernel) (by decide +kernel)

def bS1N : AltSeq Nat := ⟨prices [40,50,42,48,32,36,33,35,24,29,25,28,16,20,17,27,8,12], by decide +kernel⟩
def rowS1N : CutChain bS1N.items.length := ⟨[0,4,8,12,16], by decide +kernel, by decide +kernel, by decide +kernel⟩
def tS1N : LevelTower (sameLevelRule 1 noCapRule) .firstSegment bS1N :=
  mkOneRowTower (sameLevelRule 1 noCapRule) .firstSegment bS1N rowS1N (by decide +kernel) (by decide +kernel)

def bC22 : AltSeq Nat := ⟨prices [18,14,16,1,10,7,19,18,19,3,6,3,9,8,15,12,19,18,19,16,18,12,15], by decide +kernel⟩
def rowC22 : CutChain bC22.items.length := ⟨[0,3,6,9,12,16,21], by decide +kernel, by decide +kernel, by decide +kernel⟩
def tC22 : LevelTower D .firstSegment bC22 :=
  mkOneRowTower D .firstSegment bC22 rowC22 (by decide +kernel) (by decide +kernel)

def bN28 : AltSeq Nat := ⟨prices [7,14,11,13,12,19,14,17,3,16,11,12,2,15,5,8,4,6,1,4,1,12,4,19,9,12,10,15,14], by decide +kernel⟩
def rowN28 : CutChain bN28.items.length := ⟨[0,5,10,14,18,23,27], by decide +kernel, by decide +kernel, by decide +kernel⟩
def tN28 : LevelTower noCapRule .firstSegment bN28 :=
  mkOneRowTower noCapRule .firstSegment bN28 rowN28 (by decide +kernel) (by decide +kernel)

theorem recovered_S1C :
    bS1C.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 1 D) .firstSegment bS1C) ∧
    ValidDecomp tS1C = true ∧ IsTopZeroCanonical tS1C = true ∧ tS1C.cuts = [[0,3,6,9,12]] := by
  have hz : bS1C.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide +kernel
  have hv : ValidDecomp tS1C = true := by decide +kernel
  have hnew : IsTopZeroCanonical tS1C = true := by decide +kernel
  have hnotold : IsLocalCanonical tS1C = false := by decide +kernel
  exact ⟨hz, no_old_of_new_not_old tS1C hnew hnotold, hv, hnew, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem recovered_S1N :
    bS1N.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 1 noCapRule) .firstSegment bS1N) ∧
    ValidDecomp tS1N = true ∧ IsTopZeroCanonical tS1N = true ∧ tS1N.cuts = [[0,4,8,12,16]] := by
  have hz : bS1N.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide +kernel
  have hv : ValidDecomp tS1N = true := by decide +kernel
  have hnew : IsTopZeroCanonical tS1N = true := by decide +kernel
  have hnotold : IsLocalCanonical tS1N = false := by decide +kernel
  exact ⟨hz, no_old_of_new_not_old tS1N hnew hnotold, hv, hnew, rfl⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem recovered_C22 :
    bC22.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp D .firstSegment bC22) ∧
    ValidDecomp tC22 = true ∧ IsTopZeroCanonical tC22 = true ∧ tC22.cuts = [[0,3,6,9,12,16,21]] := by
  have hz : bC22.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide +kernel
  have hv : ValidDecomp tC22 = true := by decide +kernel
  have hnew : IsTopZeroCanonical tC22 = true := by decide +kernel
  have hnotold : IsLocalCanonical tC22 = false := by decide +kernel
  exact ⟨hz, no_old_of_new_not_old tC22 hnew hnotold, hv, hnew, rfl⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem recovered_N28 :
    bN28.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp noCapRule .firstSegment bN28) ∧
    ValidDecomp tN28 = true ∧ IsTopZeroCanonical tN28 = true ∧ tN28.cuts = [[0,5,10,14,18,23,27]] := by
  have hz : bN28.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide +kernel
  have hv : ValidDecomp tN28 = true := by decide +kernel
  have hnew : IsTopZeroCanonical tN28 = true := by decide +kernel
  have hnotold : IsLocalCanonical tN28 = false := by decide +kernel
  exact ⟨hz, no_old_of_new_not_old tN28 hnew hnotold, hv, hnew, rfl⟩

-- 非空正例见证：三条规则在 bPos 上拒绝空塔且新旧规范给出同一非空塔
def rowPos05 : CutChain bPos.items.length := ⟨[0, 5], by decide +kernel, by decide +kernel, by decide +kernel⟩
def rowPos03 : CutChain bPos.items.length := ⟨[0, 3], by decide +kernel, by decide +kernel, by decide +kernel⟩
def tPosC : LevelTower D .firstSegment bPos :=
  mkOneRowTower D .firstSegment bPos rowPos05 (by decide +kernel) (by decide +kernel)
def tPosN : LevelTower noCapRule .firstSegment bPos :=
  mkOneRowTower noCapRule .firstSegment bPos rowPos05 (by decide +kernel) (by decide +kernel)
def tPosS : LevelTower (sameLevelRule 0 noCapRule) .firstSegment bPos :=
  mkOneRowTower (sameLevelRule 0 noCapRule) .firstSegment bPos rowPos03 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem pos_checks_carry :
    IsTopZeroCanonical (emptyTower D .firstSegment bPos) = false ∧
    ValidDecomp tPosC = true ∧ IsLocalCanonical tPosC = true ∧ IsTopZeroCanonical tPosC = true ∧
    ∀ a : TopZeroDecomp D .firstSegment bPos, a.val.cuts = [[0, 5]] := by
  have h1 : IsTopZeroCanonical (emptyTower D .firstSegment bPos) = false := by decide +kernel
  have h2 : ValidDecomp tPosC = true := by decide +kernel
  have h3 : IsLocalCanonical tPosC = true := by decide +kernel
  have h4 : IsTopZeroCanonical tPosC = true := z1 tPosC h3
  exact ⟨h1, h2, h3, h4, fun a => z2 a.val tPosC a.property.2 h4⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem pos_checks_nocap :
    IsTopZeroCanonical (emptyTower noCapRule .firstSegment bPos) = false ∧
    ValidDecomp tPosN = true ∧ IsLocalCanonical tPosN = true ∧ IsTopZeroCanonical tPosN = true ∧
    ∀ a : TopZeroDecomp noCapRule .firstSegment bPos, a.val.cuts = [[0, 5]] := by
  have h1 : IsTopZeroCanonical (emptyTower noCapRule .firstSegment bPos) = false := by decide +kernel
  have h2 : ValidDecomp tPosN = true := by decide +kernel
  have h3 : IsLocalCanonical tPosN = true := by decide +kernel
  have h4 : IsTopZeroCanonical tPosN = true := z1 tPosN h3
  exact ⟨h1, h2, h3, h4, fun a => z2 a.val tPosN a.property.2 h4⟩

theorem pos_checks_sameLevel :
    IsTopZeroCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bPos) = false ∧
    ValidDecomp tPosS = true ∧ IsLocalCanonical tPosS = true ∧ IsTopZeroCanonical tPosS = true ∧
    ∀ a : TopZeroDecomp (sameLevelRule 0 noCapRule) .firstSegment bPos, a.val.cuts = [[0, 3]] := by
  have h1 : IsTopZeroCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bPos) = false := by decide +kernel
  have h2 : ValidDecomp tPosS = true := by decide +kernel
  have h3 : IsLocalCanonical tPosS = true := by decide +kernel
  have h4 : IsTopZeroCanonical tPosS = true := z1 tPosS h3
  exact ⟨h1, h2, h3, h4, fun a => z2 a.val tPosS a.property.2 h4⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem ends1_witnesses_proved :
    D.ends 0 bC.items [] 0 = [] ∧ D.ends 0 bC.items [] 1 = [(6, 0)] ∧
    noCapRule.ends 0 bN.items [] 0 = [] ∧ noCapRule.ends 0 bN.items [] 1 = [(6, 0)] ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 0 = [] ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 1 = [(4, 0)] ∧
    (sameLevelRule 0 D).ends 0 bS.items [] 0 = [] ∧
    (sameLevelRule 0 D).ends 0 bS.items [] 1 = [(4, 0)] := by
  decide +kernel

end Witnesses

/-! ## 第三部分：E 项（规则侧问题登记，不裁）在 1,0,3,2,3 上的各候选求值 -/

section RuleSideCandidates

/-- 候选 E-B（搜前导段并吸收进块）：目标层从起点 `i` 搜索首个成核窗 `s = firstSeedFrom xs i`，
将 `[i, s + 3)` 整块视为一个完成块（包含前导段）。仅供登记对比，不作裁定。 -/
def sameLevelAbsorbLeadRule (atDepth : Nat) (sub : BlockRule.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    if k < atDepth then sub.rank k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s => if j == s + 3 then some 0 else none
      | none => none
    else none
  confirmed k xs past i j :=
    if k < atDepth then sub.confirmed k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s => j == s + 3
      | none => false
    else false

def rowBS04 : CutChain bS.items.length := ⟨[0, 4], by decide +kernel, by decide +kernel, by decide +kernel⟩
def tBS04 : LevelTower (sameLevelAbsorbLeadRule 0 noCapRule) .firstSegment bS :=
  mkOneRowTower (sameLevelAbsorbLeadRule 0 noCapRule) .firstSegment bS rowBS04
    (by decide +kernel) (by decide +kernel)

/-- 在 `1,0,3,2,3`（即 `bS`）上对比现行同级别规则与「吸收前导段」候选的内核求值：
- 现行规则：`ends(0) = []`，`ends(1) = [(4, 0)]`；旧规范无塔，新规范唯一塔为空塔 `[]`。
- 吸收前导段候选：`firstSeedFrom = some 1`，`ends(0) = [(4, 0)]`，`tBS04`（切点 `[[0, 4]]`）同时满足 `ValidDecomp`、`IsLocalCanonical`、`IsTopZeroCanonical`。
- 跳过前导段但不吸收（只取核 `[1, 4)`）：`firstSeedFrom = some 1` 且 `Center.window? bS 1 4` 存在，但块起点为 1 而非 0，无法表示为锚定 0 的 `LevelTower` 行。 -/
theorem ruleSide_bS_candidates_eval :
    firstSeedFrom bS.items 0 = some 1 ∧
    (Center.window? bS.items 0 3).isSome = false ∧
    (Center.window? bS.items 1 4).isSome = true ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 0 = [] ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 1 = [(4, 0)] ∧
    (sameLevelAbsorbLeadRule 0 noCapRule).ends 0 bS.items [] 0 = [(4, 0)] ∧
    ValidDecomp tBS04 = true ∧
    IsLocalCanonical tBS04 = true ∧
    IsTopZeroCanonical tBS04 = true := by
  decide +kernel

end RuleSideCandidates

#print axioms carry_minThree_param
#print axioms carry_det_param
#print axioms z4_carry_param_all
#print axioms z4_sameLevel_carry_param_all
#print axioms missing_S_any
#print axioms sameLevel_succ_empty_carry
#print axioms sameLevel_succ_empty_nocap
#print axioms sameLevel0_nonempty_is_old
#print axioms sameLevel0_no_nonempty_recovered
#print axioms recovered_S1C
#print axioms recovered_S1N
#print axioms recovered_C22
#print axioms recovered_N28
#print axioms pos_checks_carry
#print axioms pos_checks_nocap
#print axioms pos_checks_sameLevel
#print axioms ends1_witnesses_proved
#print axioms ruleSide_bS_candidates_eval

end PreTower.Existence
