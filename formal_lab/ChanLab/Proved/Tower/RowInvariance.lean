module

public import ChanLab.Proved.Tower.Invariance
public import ChanLab.Proved.Tower.Prefix
public import Chan.Proofs.InterfaceLaws

/-!
# 单层切点行走与已确认行的严格保序不变性

本模块补充 `walkRow` 与 `confirmedRow` 在满足主线 `InterfaceLaws` 的规则下
对严格保序嵌入 `Seg.mapEmb` 的不变性定理，并给出三条现行规则的无前提推论
（以及跨规则比较所需的合取推论），作为小模型塔属性表的 `backed_by` 背书。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

public section

/-- 辅助引理：当规则在某一变换 `ϕ` 下同时保持 `rank` 与 `confirmed` 不变时，`confirmedWalk` 的结果不变。 -/
theorem confirmedWalk_map_invariant {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (ϕ : Seg A → Seg B) (k : Nat) (xs : List (Seg A))
    (hrank : ∀ past i j, r.rank k (xs.map ϕ) past i j = r.rank k xs past i j)
    (hconf : ∀ past i j, r.confirmed k (xs.map ϕ) past i j = r.confirmed k xs past i j)
    (past : List Nat) (i : Nat) :
    confirmedWalk r k (xs.map ϕ) past i = confirmedWalk r k xs past i := by
  have hends : ∀ p a, r.ends k (xs.map ϕ) p a = r.ends k xs p a := by
    intro p a
    unfold BlockRule.ends
    simp only [List.length_map, hrank]
  have hpref : ∀ p a b, r.preferred k (xs.map ϕ) p a b = r.preferred k xs p a b := by
    intro p a b
    unfold BlockRule.preferred
    simp only [hrank, List.length_map, hends]
  have hwin : ∀ p a, winners r k (xs.map ϕ) p a = winners r k xs p a := by
    intro p a
    unfold winners
    simp only [hends, hpref]
  rw [confirmedWalk]
  split
  · rename_i j hj
    have hj' : winners r k xs past i = [j] := (hwin past i).symm.trans hj
    obtain ⟨_, hm⟩ := winner_mem r k xs hj'
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    rw [hconf past i j]
    by_cases hc : r.confirmed k xs past i j = true
    · simp only [hc, ↓reduceIte]
      conv_rhs => rw [confirmedWalk]
      split
      · rename_i j' hj2
        rw [hj'] at hj2
        simp only [List.cons.injEq, and_true] at hj2
        subst hj2
        simp only [hc, ↓reduceIte]
        exact congrArg (j :: ·) (confirmedWalk_map_invariant ϕ k xs hrank hconf (i :: past) j)
      · rename_i hne
        exact False.elim (hne j hj')
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      conv_rhs => rw [confirmedWalk]
      split
      · rename_i j' hj2
        rw [hj'] at hj2
        simp only [List.cons.injEq, and_true] at hj2
        subst hj2
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
      · rfl
  · rename_i hne
    conv_rhs => rw [confirmedWalk]
    split
    · rename_i j' hj2
      exact False.elim (hne j' ((hwin past i).trans hj2))
    · rfl
termination_by xs.length - i

/-- 保序不变性（接口律版）：满足主线 `InterfaceLaws` 的规则，`walkRow` 在严格保序嵌入下不变。 -/
theorem walkRow_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (k : Nat)
    (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    walkRow r k (xs.map (Seg.mapEmb f)) past i = walkRow r k xs past i := by
  apply walkRow_map_invariant (Seg.mapEmb f) k xs
  intro p a b
  have h := hlaws k xs xs f p a b
  unfold checkStageInterfaceLaws at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2.1

/-- 保序不变性（接口律版）：满足主线 `InterfaceLaws` 的规则，`confirmedWalk` 在严格保序嵌入下不变。 -/
theorem confirmedWalk_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (k : Nat)
    (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    confirmedWalk r k (xs.map (Seg.mapEmb f)) past i = confirmedWalk r k xs past i := by
  apply confirmedWalk_map_invariant (Seg.mapEmb f) k xs
  · intro p a b
    have h := hlaws k xs xs f p a b
    unfold checkStageInterfaceLaws at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2.1
  · intro p a b
    have h := hlaws k xs xs f p a b
    unfold checkStageInterfaceLaws at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2.2

/-- 保序不变性（接口律版）：满足主线 `InterfaceLaws` 的规则，`confirmedRow` 在严格保序嵌入下不变。 -/
theorem confirmedRow_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (k : Nat)
    (f : OrderEmb A B) (xs : List (Seg A)) :
    confirmedRow r k (xs.map (Seg.mapEmb f)) = confirmedRow r k xs :=
  confirmedWalk_mapEmb hlaws k f xs [] 0

/-- 无前提推论（默认九段规则）：`walkRow` 在严格保序嵌入下不变。 -/
theorem walkRow_carry_default_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    walkRow (carryNineRule CarryNineParams.default) k (xs.map (Seg.mapEmb f)) past i =
      walkRow (carryNineRule CarryNineParams.default) k xs past i :=
  walkRow_mapEmb carryNine_default_interfaceLaws k f xs past i

/-- 无前提推论（无上限规则，`Type 0`）：`walkRow` 在严格保序嵌入下不变。 -/
theorem walkRow_nocap_mapEmb {A B : Type} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    walkRow noCapRule k (xs.map (Seg.mapEmb f)) past i =
      walkRow noCapRule k xs past i :=
  walkRow_mapEmb nocap_interfaceLaws k f xs past i

/-- 无前提推论（0 级同级别规则）：`walkRow` 在严格保序嵌入下不变。 -/
theorem walkRow_sameLevel_zero_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k
        (xs.map (Seg.mapEmb f)) past i =
      walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k xs past i :=
  walkRow_mapEmb (sameLevel_zero_interfaceLaws (carryNineRule CarryNineParams.default))
    k f xs past i

/-- 无前提推论（默认九段规则）：`confirmedRow` 在严格保序嵌入下不变。 -/
theorem confirmedRow_carry_default_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) :
    confirmedRow (carryNineRule CarryNineParams.default) k (xs.map (Seg.mapEmb f)) =
      confirmedRow (carryNineRule CarryNineParams.default) k xs :=
  confirmedRow_mapEmb carryNine_default_interfaceLaws k f xs

/-- 无前提推论（无上限规则，`Type 0`）：`confirmedRow` 在严格保序嵌入下不变。 -/
theorem confirmedRow_nocap_mapEmb {A B : Type} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) :
    confirmedRow noCapRule k (xs.map (Seg.mapEmb f)) =
      confirmedRow noCapRule k xs :=
  confirmedRow_mapEmb nocap_interfaceLaws k f xs

/-- 无前提推论（0 级同级别规则）：`confirmedRow` 在严格保序嵌入下不变。 -/
theorem confirmedRow_sameLevel_zero_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) :
    confirmedRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k
        (xs.map (Seg.mapEmb f)) =
      confirmedRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k xs :=
  confirmedRow_mapEmb (sameLevel_zero_interfaceLaws (carryNineRule CarryNineParams.default))
    k f xs

/-- 跨规则推论（默认九段与无上限，`Type 0`）：两规则的 `walkRow` 在严格保序嵌入下同时不变。 -/
theorem walkRow_carry_nocap_mapEmb {A B : Type} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    walkRow (carryNineRule CarryNineParams.default) k (xs.map (Seg.mapEmb f)) past i =
        walkRow (carryNineRule CarryNineParams.default) k xs past i ∧
      walkRow noCapRule k (xs.map (Seg.mapEmb f)) past i =
        walkRow noCapRule k xs past i :=
  ⟨walkRow_carry_default_mapEmb k f xs past i, walkRow_nocap_mapEmb k f xs past i⟩

/-- 跨规则推论（默认九段与 0 级同级别）：两规则的 `walkRow` 在严格保序嵌入下同时不变。 -/
theorem walkRow_carry_sameLevel_zero_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    walkRow (carryNineRule CarryNineParams.default) k (xs.map (Seg.mapEmb f)) past i =
        walkRow (carryNineRule CarryNineParams.default) k xs past i ∧
      walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k
          (xs.map (Seg.mapEmb f)) past i =
        walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) k xs past i :=
  ⟨walkRow_carry_default_mapEmb k f xs past i, walkRow_sameLevel_zero_mapEmb k f xs past i⟩

end

end ChanLab.Tower
