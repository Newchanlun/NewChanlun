module

public import ChanLab.Proved.Tower.Prefix
public import Chan.Proofs.InterfaceLaws
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 前缀稳定性的三条现行规则实例与反面见证

1. 三条现行规则各给第一层稳定性的无前提推论，以及整塔形式的无前提推论；
2. 无上限规则与 0 级同级别规则凡有评分即已确认，已确认行等于规范行，规范塔整体前缀稳定，
   因而这两条规则不存在「延拓改写未确认切点」的反面见证；
3. 默认九段规则的反面见证：7 段折线在第 4 段末切出未确认块，延拓一段后该切点被改写为第 7 段末。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

@[expose] public section

/-- 反面见证折线（7 段）`0,3,2,3,0,1,0`。 -/
def rewriteShortSeq : AltSeq Nat :=
  ⟨prices [0, 3, 2, 3, 0, 1, 0], by decide +kernel⟩

/-- 反面见证折线的一段延拓（8 段）`0,3,2,3,0,1,0,1`。 -/
def rewriteLongSeq : AltSeq Nat :=
  ⟨prices [0, 3, 2, 3, 0, 1, 0, 1], by decide +kernel⟩

end

public section

/-- 实例（默认九段规则）：段列 `xs` 是 `ys` 的前缀时，第一层已确认行是 `ys` 上规范行与已确认行的前缀。 -/
theorem confirmedRow_stable_carry {P : Type u} [LinearOrder P] (k : Nat)
    {xs ys : List (Seg P)} (hp : xs <+: ys) :
    confirmedRow (carryNineRule CarryNineParams.default) k xs <+:
        walkRow (carryNineRule CarryNineParams.default) k ys [] 0 ∧
      confirmedRow (carryNineRule CarryNineParams.default) k xs <+:
        confirmedRow (carryNineRule CarryNineParams.default) k ys :=
  ⟨confirmedRow_prefix_walkRow (carryNine_interfaceLaws _) carry_det k hp,
    confirmedRow_mono (carryNine_interfaceLaws _) carry_det k hp⟩

/-- 实例（无上限规则，`Type 0`）：段列 `xs` 是 `ys` 的前缀时，第一层已确认行是 `ys` 上规范行与已确认行的前缀。 -/
theorem confirmedRow_stable_nocap {P : Type} [LinearOrder P] (k : Nat)
    {xs ys : List (Seg P)} (hp : xs <+: ys) :
    confirmedRow noCapRule k xs <+: walkRow noCapRule k ys [] 0 ∧
      confirmedRow noCapRule k xs <+: confirmedRow noCapRule k ys :=
  ⟨confirmedRow_prefix_walkRow nocap_interfaceLaws nocap_det k hp,
    confirmedRow_mono nocap_interfaceLaws nocap_det k hp⟩

/-- 实例（0 级同级别规则）：段列 `xs` 是 `ys` 的前缀时，第一层已确认行是 `ys` 上规范行与已确认行的前缀。 -/
theorem confirmedRow_stable_same0 {P : Type u} [LinearOrder P] (k : Nat)
    {xs ys : List (Seg P)} (hp : xs <+: ys) :
    confirmedRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k xs <+:
        walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k ys [] 0 ∧
      confirmedRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k xs <+:
        confirmedRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k ys :=
  ⟨confirmedRow_prefix_walkRow (sameLevel_interfaceLaws 0 _ (carryNine_interfaceLaws _))
      (sameLevel_zero_det _) k hp,
    confirmedRow_mono (sameLevel_interfaceLaws 0 _ (carryNine_interfaceLaws _))
      (sameLevel_zero_det _) k hp⟩

/-- 整塔实例（默认九段规则）：底层段列成前缀时，已确认塔每一行都是延拓后规范塔与已确认塔对应行的前缀。 -/
theorem confirmedCuts_stable_carry {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base base' : AltSeq P} (hp : base.items <+: base'.items) (m : Nat) {row : List Nat}
    (h : (confirmedCuts (carryNineRule CarryNineParams.default) dir base)[m]? = some row) :
    (∃ row', (canonicalCuts (carryNineRule CarryNineParams.default) dir base')[m]? = some row' ∧
        row <+: row') ∧
      (∃ row', (confirmedCuts (carryNineRule CarryNineParams.default) dir base')[m]? = some row' ∧
        row <+: row') :=
  confirmedCuts_stable (carryNine_interfaceLaws _) carry_det hp m h

/-- 辅助引理：无上限规则凡有评分即已确认。 -/
theorem nocap_total {P : Type} [LinearOrder P] (k : Nat) (xs : List (Seg P)) (past : List Nat)
    (i j : Nat) (h : (noCapRule.rank k xs past i j).isSome = true) :
    noCapRule.confirmed k xs past i j = true := by
  simp only [noCapRule] at h ⊢
  split at h <;> simp_all

/-- 辅助引理：0 级同级别规则凡有评分即已确认。 -/
theorem same0_total {P : Type u} [LinearOrder P] (sub : BlockRule.{u}) (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i j : Nat)
    (h : ((sameLevelRule 0 sub).rank k xs past i j).isSome = true) :
    (sameLevelRule 0 sub).confirmed k xs past i j = true := by
  simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte] at h ⊢
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, hw⟩ := hc
    simp [hw]
  · simp at h

/-- 无上限规则：任意层深与段列上已确认行等于规范行（没有未确认切点）。 -/
theorem confirmedRow_eq_walkRow_nocap {P : Type} [LinearOrder P] (k : Nat) (xs : List (Seg P)) :
    confirmedRow noCapRule k xs = walkRow noCapRule k xs [] 0 :=
  confirmedWalk_eq_walkRow k xs (nocap_total k xs) [] 0

/-- 0 级同级别规则：任意层深与段列上已确认行等于规范行（没有未确认切点）。 -/
theorem confirmedRow_eq_walkRow_same0 {P : Type u} [LinearOrder P] (k : Nat) (xs : List (Seg P)) :
    confirmedRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k xs =
      walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k xs [] 0 :=
  confirmedWalk_eq_walkRow k xs (same0_total _ k xs) [] 0

/-- 整塔实例（无上限规则）：底层段列成前缀时，规范塔每一行都是延拓后规范塔对应行的前缀。 -/
theorem canonicalCuts_stable_nocap {P : Type} [LinearOrder P] {dir : CoarseDirPolicy}
    {base base' : AltSeq P} (hp : base.items <+: base'.items) (m : Nat) {row : List Nat}
    (h : (canonicalCuts noCapRule dir base)[m]? = some row) :
    ∃ row', (canonicalCuts noCapRule dir base')[m]? = some row' ∧ row <+: row' :=
  canonicalCuts_stable_of_total nocap_interfaceLaws nocap_det nocap_total hp m h

/-- 整塔实例（0 级同级别规则）：底层段列成前缀时，规范塔每一行都是延拓后规范塔对应行的前缀。 -/
theorem canonicalCuts_stable_same0 {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base base' : AltSeq P} (hp : base.items <+: base'.items) (m : Nat) {row : List Nat}
    (h : (canonicalCuts (sameLevelRule 0 (carryNineRule CarryNineParams.default)) dir base)[m]? =
      some row) :
    ∃ row', (canonicalCuts (sameLevelRule 0 (carryNineRule CarryNineParams.default)) dir base')[m]? =
      some row' ∧ row <+: row' :=
  canonicalCuts_stable_of_total (sameLevel_interfaceLaws 0 _ (carryNine_interfaceLaws _))
    (sameLevel_zero_det _) (same0_total _) hp m h

/-- 反面见证（默认九段规则，第一层）：7 段折线 `0,3,2,3,0,1,0` 是 8 段折线 `0,3,2,3,0,1,0,1` 的前缀；
前者第 0 层规范行为 `[4]` 而已确认行为空，延拓一段后规范行变为 `[7]`，切点 4 被改写。 -/
theorem carry_unconfirmed_cut_rewritten :
    rewriteShortSeq.items <+: rewriteLongSeq.items ∧
    walkRow (carryNineRule CarryNineParams.default) 0 rewriteShortSeq.items [] 0 = [4] ∧
    confirmedRow (carryNineRule CarryNineParams.default) 0 rewriteShortSeq.items = [] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 rewriteLongSeq.items [] 0 = [7] := by
  decide +kernel

/-- 反面见证（默认九段规则，整塔）：同一对折线上规范塔由 `[[0, 4]]` 改写为 `[[0, 7]]`，
而已确认塔为空塔。 -/
theorem carry_unconfirmed_tower_rewritten :
    canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment rewriteShortSeq = [[0, 4]] ∧
    confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment rewriteShortSeq = [] ∧
    canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment rewriteLongSeq = [[0, 7]] := by
  decide +kernel

end

end ChanLab.Tower
