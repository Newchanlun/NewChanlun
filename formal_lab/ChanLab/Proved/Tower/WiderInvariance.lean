module

public import ChanLab.Proved.Tower.RowInvariance
public import ChanLab.Proved.Tower.WiderConfirm
import Chan.Proofs.AltBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.SymmetryBasics

/-!
# 更宽确认条件与更宽已确认行的严格保序不变性（#2634）

本模块证明默认九段规则的更宽确认条件 `widerConfirmed`、更宽已确认行走 `widerConfirmedWalk`
与更宽已确认切点行 `widerConfirmedRow` 在严格保序嵌入 `Seg.mapEmb` 下保持不变，
并给出无前提推论及与原 `confirmedRow` 联合不变的合取推论，作为小模型塔属性表
`formal_lab/tools/smallmodel/tower_wider.json` 的 `backed_by` 背书与 `memo` 缓存依据。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.AltBasics Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics
open Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics

universe u

public section

/-- 辅助引理：3 段极短脱核块条件 `isShortThreeBreak` 在严格保序嵌入下不变。 -/
theorem isShortThreeBreak_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (i j : Nat) :
    isShortThreeBreak (xs.map (Seg.mapEmb f)) i j = isShortThreeBreak xs i j := by
  unfold isShortThreeBreak
  rw [window?_mapEmb, List.getElem?_map, List.getElem?_map]
  cases Center.window? xs i (i + 3) <;> cases xs[i + 2]? <;> cases xs[i + 3]? <;> try rfl
  rename_i z s2 leave
  simp only [Option.map_some, extendsWith_mapEmb, seg_mapEmb_zigEnd, seg_mapEmb_zigStart]
  have hdir : (Seg.mapEmb f s2).dir = s2.dir := rfl
  have hdir' : (Seg.mapEmb f leave).dir = leave.dir := rfl
  have hinj : (f.apply s2.zigEnd = f.apply leave.zigStart) ↔ (s2.zigEnd = leave.zigStart) :=
    ⟨fun h => emb_injective f h, fun h => congrArg f.apply h⟩
  simp only [hdir, hdir', hinj]

/-- 无前提推论（默认九段规则）：`widerConfirmed` 在严格保序嵌入下不变。 -/
theorem widerConfirmed_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    widerConfirmed k (xs.map (Seg.mapEmb f)) past i j = widerConfirmed k xs past i j := by
  unfold widerConfirmed
  have h := carryNine_default_interfaceLaws k xs xs f past i j
  unfold checkStageInterfaceLaws at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1.1.2.2, isShortThreeBreak_mapEmb]

/-- 无前提推论（默认九段规则）：`widerConfirmedWalk` 在严格保序嵌入下不变。 -/
theorem widerConfirmedWalk_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    widerConfirmedWalk k (xs.map (Seg.mapEmb f)) past i = widerConfirmedWalk k xs past i := by
  have hrank : ∀ p a b,
      (carryNineRule CarryNineParams.default).rank k (xs.map (Seg.mapEmb f)) p a b =
      (carryNineRule CarryNineParams.default).rank k xs p a b := by
    intro p a b
    have h := carryNine_default_interfaceLaws k xs xs f p a b
    unfold checkStageInterfaceLaws at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2.1
  have hends : ∀ p a,
      (carryNineRule CarryNineParams.default).ends k (xs.map (Seg.mapEmb f)) p a =
      (carryNineRule CarryNineParams.default).ends k xs p a := by
    intro p a
    unfold BlockRule.ends
    simp only [List.length_map, hrank]
  have hpref : ∀ p a b,
      (carryNineRule CarryNineParams.default).preferred k (xs.map (Seg.mapEmb f)) p a b =
      (carryNineRule CarryNineParams.default).preferred k xs p a b := by
    intro p a b
    unfold BlockRule.preferred
    simp only [hrank, List.length_map, hends]
  have hwin : ∀ p a,
      winners (carryNineRule CarryNineParams.default) k (xs.map (Seg.mapEmb f)) p a =
      winners (carryNineRule CarryNineParams.default) k xs p a := by
    intro p a
    unfold winners
    simp only [hends, hpref]
  rw [widerConfirmedWalk]
  split
  · rename_i j hj
    have hj' : winners (carryNineRule CarryNineParams.default) k xs past i = [j] :=
      (hwin past i).symm.trans hj
    obtain ⟨_, hm⟩ := winner_mem _ k xs hj'
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    rw [widerConfirmed_mapEmb]
    by_cases hc : widerConfirmed k xs past i j = true
    · simp only [hc, ↓reduceIte]
      conv_rhs => rw [widerConfirmedWalk]
      split
      · rename_i j' hj2
        rw [hj'] at hj2
        simp only [List.cons.injEq, and_true] at hj2
        subst hj2
        simp only [hc, ↓reduceIte]
        exact congrArg (j :: ·) (widerConfirmedWalk_mapEmb k f xs (i :: past) j)
      · rename_i hne
        exact False.elim (hne j hj')
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      conv_rhs => rw [widerConfirmedWalk]
      split
      · rename_i j' hj2
        rw [hj'] at hj2
        simp only [List.cons.injEq, and_true] at hj2
        subst hj2
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
      · rfl
  · rename_i hne
    conv_rhs => rw [widerConfirmedWalk]
    split
    · rename_i j' hj2
      exact False.elim (hne j' ((hwin past i).trans hj2))
    · rfl
termination_by xs.length - i

/-- 无前提推论（默认九段规则）：`widerConfirmedRow` 在严格保序嵌入下不变。 -/
theorem widerConfirmedRow_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) :
    widerConfirmedRow k (xs.map (Seg.mapEmb f)) = widerConfirmedRow k xs :=
  widerConfirmedWalk_mapEmb k f xs [] 0

/-- 跨首元推论（默认九段规则）：`widerConfirmedRow` 与原 `confirmedRow` 在严格保序嵌入下同时不变。 -/
theorem widerConfirmedRow_and_confirmedRow_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (f : OrderEmb A B) (xs : List (Seg A)) :
    widerConfirmedRow k (xs.map (Seg.mapEmb f)) = widerConfirmedRow k xs ∧
      confirmedRow (carryNineRule CarryNineParams.default) k (xs.map (Seg.mapEmb f)) =
        confirmedRow (carryNineRule CarryNineParams.default) k xs :=
  ⟨widerConfirmedRow_mapEmb k f xs, confirmedRow_carry_default_mapEmb k f xs⟩

end

end ChanLab.Tower
