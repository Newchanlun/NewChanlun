module

public import ChanLab.Proved.Tower.Evaluator
public import Chan.Proofs.InterfaceLaws

/-!
# 规范级别塔求值器的保序不变性与镜像不变性

本模块证明 `canonicalCuts` 在严格保序嵌入 `OrderEmb` 与上下镜像 `dualAltSeq` 下保持不变。
最弱前提仅需规则的 `rank` 在严格保序嵌入（或对偶）下不变，无需 `DeterministicRule`、`MinThree` 或其余接口律子句；
作为直接推论，满足主线 `InterfaceLaws` 的规则均满足两项不变性，并给出三条现行规则的实例推论。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

@[expose] public section

/-- 阶段上的严格保序嵌入映射：仅变换段列价格，保持底层原始坐标不变。 -/
def mapStageEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (s : Stage A) : Stage B :=
  ⟨s.items.map (Seg.mapEmb f), s.raw⟩

/-- 阶段上的镜像对偶映射：逐段取 `dualSeg`，保持底层原始坐标不变。 -/
def dualStage {A : Type u} [LinearOrder A] (s : Stage A) : Stage (OrderDual A) :=
  ⟨s.items.map dualSeg, s.raw⟩

end

public section

/-- 辅助引理：`List.mapM` 与 `Option.map` 在逐项映射下交换。 -/
theorem mapM_option_map {α β γ : Type _} (l : List α) (g : α → Option β) (ϕ : β → γ) :
    l.mapM (fun x => (g x).map ϕ) = (l.mapM g).map (List.map ϕ) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons, bind_pure_comp]
    cases g a with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      rw [ih]
      cases as.mapM g <;> rfl

/-- 辅助引理：当规则在某一变换 `ϕ` 下保持 `rank` 不变时，`walkRow` 的结果不变。 -/
theorem walkRow_map_invariant {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (ϕ : Seg A → Seg B) (k : Nat) (xs : List (Seg A))
    (hrank : ∀ past i j, r.rank k (xs.map ϕ) past i j = r.rank k xs past i j)
    (past : List Nat) (i : Nat) :
    walkRow r k (xs.map ϕ) past i = walkRow r k xs past i := by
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
  rw [walkRow, walkRow]
  split
  · rename_i j hj
    have hj' : winners r k xs past i = [j] := (hwin past i).symm.trans hj
    obtain ⟨_, hm⟩ := winner_mem r k xs hj'
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    split
    · rename_i j' hj2
      rw [hj'] at hj2
      simp only [List.cons.injEq, and_true] at hj2
      subst hj2
      exact congrArg (j :: ·) (walkRow_map_invariant ϕ k xs hrank (i :: past) j)
    · rename_i hne
      exact False.elim (hne j hj')
  · rename_i hne
    split
    · rename_i j' hj2
      exact False.elim (hne j' ((hwin past i).trans hj2))
    · rfl
termination_by xs.length - i

/-- 辅助引理：`Stage.ascend` 与严格保序嵌入 `mapStageEmb` 交换。 -/
theorem ascend_mapStageEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (s : Stage A) (dir : CoarseDirPolicy) (raw : List Nat) :
    (mapStageEmb f s).ascend dir raw =
      (s.ascend dir raw).map (fun p => (p.1, mapStageEmb f p.2)) := by
  unfold Stage.ascend mapStageEmb
  dsimp only
  split
  · rfl
  · have hmap : ((raw.map fun j => s.raw.idxOf j).zip (raw.map fun j => s.raw.idxOf j).tail).mapM
        (fun p => BlockRule.coarsen (s.items.map (Seg.mapEmb f)) p.1 p.2 dir) =
        (((raw.map fun j => s.raw.idxOf j).zip (raw.map fun j => s.raw.idxOf j).tail).mapM
          (fun p => BlockRule.coarsen s.items p.1 p.2 dir)).map (List.map (Seg.mapEmb f)) := by
      have hfn : (fun p : Nat × Nat => BlockRule.coarsen (s.items.map (Seg.mapEmb f)) p.1 p.2 dir) =
          (fun p : Nat × Nat => (BlockRule.coarsen s.items p.1 p.2 dir).map (Seg.mapEmb f)) := by
        funext p
        exact coarsen_mapEmb f s.items p.1 p.2 dir
      rw [hfn]
      exact mapM_option_map _ _ _
    simp only [Option.bind_eq_bind, hmap]
    cases ((raw.map fun j => s.raw.idxOf j).zip (raw.map fun j => s.raw.idxOf j).tail).mapM
      (fun p => BlockRule.coarsen s.items p.1 p.2 dir) <;> rfl

/-- 辅助引理：`Stage.ascend` 与镜像对偶 `dualStage` 交换。 -/
theorem ascend_dualStage {A : Type u} [LinearOrder A]
    (s : Stage A) (dir : CoarseDirPolicy) (raw : List Nat) :
    (dualStage s).ascend dir raw =
      (s.ascend dir raw).map (fun p => (p.1, dualStage p.2)) := by
  unfold Stage.ascend dualStage
  dsimp only
  split
  · rfl
  · have hmap : ((raw.map fun j => s.raw.idxOf j).zip (raw.map fun j => s.raw.idxOf j).tail).mapM
        (fun p => BlockRule.coarsen (s.items.map dualSeg) p.1 p.2 dir) =
        (((raw.map fun j => s.raw.idxOf j).zip (raw.map fun j => s.raw.idxOf j).tail).mapM
          (fun p => BlockRule.coarsen s.items p.1 p.2 dir)).map (List.map dualSeg) := by
      have hfn : (fun p : Nat × Nat => BlockRule.coarsen (s.items.map dualSeg) p.1 p.2 dir) =
          (fun p : Nat × Nat => (BlockRule.coarsen s.items p.1 p.2 dir).map dualSeg) := by
        funext p
        exact coarsen_dual s.items p.1 p.2 dir
      rw [hfn]
      exact mapM_option_map _ _ _
    simp only [Option.bind_eq_bind, hmap]
    cases ((raw.map fun j => s.raw.idxOf j).zip (raw.map fun j => s.raw.idxOf j).tail).mapM
      (fun p => BlockRule.coarsen s.items p.1 p.2 dir) <;> rfl

/-- 辅助引理（最弱前提）：若规则 `rank` 在严格保序嵌入 `f` 下不变，则 `canonicalCutsGo` 逐层不变。 -/
theorem canonicalCutsGo_mapStageEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (dir : CoarseDirPolicy) (f : OrderEmb A B)
    (hrank : ∀ k (xs : List (Seg A)) past i j,
      r.rank k (xs.map (Seg.mapEmb f)) past i j = r.rank k xs past i j)
    (k : Nat) (s : Stage A) (fuel : Nat) :
    canonicalCutsGo r dir k (mapStageEmb f s) fuel = canonicalCutsGo r dir k s fuel := by
  induction fuel generalizing k s with
  | zero => rfl
  | succ fuel ih =>
    unfold canonicalCutsGo
    have hw : walkRow r k (mapStageEmb f s).items [] 0 = walkRow r k s.items [] 0 :=
      walkRow_map_invariant (Seg.mapEmb f) k s.items (hrank k s.items) [] 0
    rw [hw]
    cases walkRow r k s.items [] 0 with
    | nil => rfl
    | cons j js =>
      dsimp only [mapStageEmb]
      rw [show (⟨s.items.map (Seg.mapEmb f), s.raw⟩ : Stage B) = mapStageEmb f s from rfl,
          ascend_mapStageEmb]
      cases s.ascend dir ((0 :: j :: js).map fun idx => s.raw[idx]?.getD 0) with
      | none => rfl
      | some p =>
        simp only [Option.map_some]
        exact congrArg (_ :: ·) (ih (k + 1) p.2)

/-- 保序不变性（最弱前提）：仅需规则的 `rank` 对严格保序嵌入 `f` 不变，整塔切点即不变。 -/
theorem canonicalCuts_mapEmb_of_rank {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (dir : CoarseDirPolicy) (f : OrderEmb A B)
    (hrank : ∀ k (xs : List (Seg A)) past i j,
      r.rank k (xs.map (Seg.mapEmb f)) past i j = r.rank k xs past i j)
    (base : AltSeq A) :
    canonicalCuts r dir (base.mapEmb f) = canonicalCuts r dir base := by
  unfold canonicalCuts
  have hstage : Stage.bottom (base.mapEmb f) = mapStageEmb f (Stage.bottom base) := by
    simp [Stage.bottom, AltSeq.mapEmb, mapStageEmb]
  rw [hstage]
  simp only [AltSeq.mapEmb, List.length_map]
  exact canonicalCutsGo_mapStageEmb dir f hrank 0 (Stage.bottom base) base.items.length

/-- 保序不变性（接口律版）：满足主线 `InterfaceLaws` 的规则，其规范塔切点对任意严格保序嵌入不变。 -/
theorem canonicalCuts_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (f : OrderEmb A B) (base : AltSeq A) :
    canonicalCuts r dir (base.mapEmb f) = canonicalCuts r dir base := by
  apply canonicalCuts_mapEmb_of_rank dir f
  intro k xs past i j
  have h := hlaws k xs xs f past i j
  unfold checkStageInterfaceLaws at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2.1

/-- 保序不变性推论（默认九段规则）。 -/
theorem canonicalCuts_carry_default_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (dir : CoarseDirPolicy) (f : OrderEmb A B) (base : AltSeq A) :
    canonicalCuts (carryNineRule CarryNineParams.default) dir (base.mapEmb f) =
      canonicalCuts (carryNineRule CarryNineParams.default) dir base :=
  canonicalCuts_mapEmb carryNine_default_interfaceLaws dir f base

/-- 保序不变性推论（无上限规则，`Type 0`）。 -/
theorem canonicalCuts_nocap_mapEmb {A B : Type} [LinearOrder A] [LinearOrder B]
    (dir : CoarseDirPolicy) (f : OrderEmb A B) (base : AltSeq A) :
    canonicalCuts noCapRule dir (base.mapEmb f) = canonicalCuts noCapRule dir base :=
  canonicalCuts_mapEmb nocap_interfaceLaws dir f base

/-- 保序不变性推论（0 级同级别规则）。 -/
theorem canonicalCuts_sameLevel_zero_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (dir : CoarseDirPolicy) (f : OrderEmb A B) (base : AltSeq A) :
    canonicalCuts (sameLevelRule 0 (carryNineRule CarryNineParams.default)) dir (base.mapEmb f) =
      canonicalCuts (sameLevelRule 0 (carryNineRule CarryNineParams.default)) dir base :=
  canonicalCuts_mapEmb
    (sameLevel_zero_interfaceLaws (carryNineRule CarryNineParams.default)) dir f base

/-- 辅助引理（最弱前提）：若规则 `rank` 在镜像对偶 `dualSeg` 下不变，则 `canonicalCutsGo` 逐层不变。 -/
theorem canonicalCutsGo_dualStage {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (dir : CoarseDirPolicy)
    (hrank : ∀ k (xs : List (Seg A)) past i j,
      r.rank k (xs.map dualSeg) past i j = r.rank k xs past i j)
    (k : Nat) (s : Stage A) (fuel : Nat) :
    canonicalCutsGo r dir k (dualStage s) fuel = canonicalCutsGo r dir k s fuel := by
  induction fuel generalizing k s with
  | zero => rfl
  | succ fuel ih =>
    unfold canonicalCutsGo
    have hw : walkRow r k (dualStage s).items [] 0 = walkRow r k s.items [] 0 :=
      walkRow_map_invariant dualSeg k s.items (hrank k s.items) [] 0
    rw [hw]
    cases walkRow r k s.items [] 0 with
    | nil => rfl
    | cons j js =>
      dsimp only [dualStage]
      rw [show (⟨s.items.map dualSeg, s.raw⟩ : Stage (OrderDual A)) = dualStage s from rfl,
          ascend_dualStage]
      cases s.ascend dir ((0 :: j :: js).map fun idx => s.raw[idx]?.getD 0) with
      | none => rfl
      | some p =>
        simp only [Option.map_some]
        exact congrArg (_ :: ·) (ih (k + 1) p.2)

/-- 镜像不变性（最弱前提）：仅需规则的 `rank` 在 `dualSeg` 下不变，整塔切点即对镜像 `dualAltSeq` 不变。 -/
theorem canonicalCuts_dual_of_rank {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (dir : CoarseDirPolicy)
    (hrank : ∀ k (xs : List (Seg A)) past i j,
      r.rank k (xs.map dualSeg) past i j = r.rank k xs past i j)
    (base : AltSeq A) :
    canonicalCuts r dir (dualAltSeq base) = canonicalCuts r dir base := by
  unfold canonicalCuts
  have hstage : Stage.bottom (dualAltSeq base) = dualStage (Stage.bottom base) := by
    simp [Stage.bottom, dualAltSeq, dualStage]
  rw [hstage]
  simp only [dualAltSeq, List.length_map]
  exact canonicalCutsGo_dualStage dir hrank 0 (Stage.bottom base) base.items.length

/-- 镜像不变性（接口律版）：满足主线 `InterfaceLaws` 的规则，其规范塔切点对上下镜像 `dualAltSeq` 不变。 -/
theorem canonicalCuts_dual {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (base : AltSeq A) :
    canonicalCuts r dir (dualAltSeq base) = canonicalCuts r dir base := by
  apply canonicalCuts_dual_of_rank dir
  intro k xs past i j
  have h := hlaws k xs xs ⟨id, fun _ _ => Iff.rfl⟩ past i j
  unfold checkStageInterfaceLaws at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.1

/-- 镜像不变性推论（默认九段规则）。 -/
theorem canonicalCuts_carry_default_dual {A : Type u} [LinearOrder A]
    (dir : CoarseDirPolicy) (base : AltSeq A) :
    canonicalCuts (carryNineRule CarryNineParams.default) dir (dualAltSeq base) =
      canonicalCuts (carryNineRule CarryNineParams.default) dir base :=
  canonicalCuts_dual carryNine_default_interfaceLaws dir base

/-- 镜像不变性推论（无上限规则，`Type 0`）。 -/
theorem canonicalCuts_nocap_dual {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) (base : AltSeq A) :
    canonicalCuts noCapRule dir (dualAltSeq base) = canonicalCuts noCapRule dir base :=
  canonicalCuts_dual nocap_interfaceLaws dir base

/-- 镜像不变性推论（0 级同级别规则）。 -/
theorem canonicalCuts_sameLevel_zero_dual {A : Type u} [LinearOrder A]
    (dir : CoarseDirPolicy) (base : AltSeq A) :
    canonicalCuts (sameLevelRule 0 (carryNineRule CarryNineParams.default)) dir (dualAltSeq base) =
      canonicalCuts (sameLevelRule 0 (carryNineRule CarryNineParams.default)) dir base :=
  canonicalCuts_dual
    (sameLevel_zero_interfaceLaws (carryNineRule CarryNineParams.default)) dir base

end

end ChanLab.Tower
