module

public import ChanLab.Proved.Signal.StructIso.Core
import Chan.Proofs.CenterBasics
import Chan.Proofs.CenterBasicsDual
import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.DirectionReadersDefs

/-! # 比价的 A/B 分解证书及其不变性

通用段列定义从 Signal 取得；本文件保留原生 A/B 证书、先嵌入后策略的中枢定理以及依赖它们的证明。
独立的 K 线证书不经此入口引入。
-/

-- Lean 按需生成方程和消去原理。这里先解析签名，下面的 export 才能把旧名直接指向同一条声明。
namespace ChanLab.Signal
variable (_ : type_of% @embOfAnti.eq_1) (_ : type_of% @embOfAnti.eq_def) (_ : type_of% @embOfAnti.eq_unfold)
variable (_ : type_of% @embOfAnti.fun_cases)
variable (_ : type_of% @mapBarAnti.eq_1) (_ : type_of% @mapBarAnti.eq_def) (_ : type_of% @mapBarAnti.eq_unfold)
variable (_ : type_of% @mapBarAnti.fun_cases)
variable (_ : type_of% @segMapAnti.eq_1) (_ : type_of% @segMapAnti.eq_def) (_ : type_of% @segMapAnti.eq_unfold)
variable (_ : type_of% @segMapAnti.fun_cases)
variable (_ : type_of% @altSeqMapAnti.eq_1) (_ : type_of% @altSeqMapAnti.eq_def)
variable (_ : type_of% @altSeqMapAnti.eq_unfold) (_ : type_of% @altSeqMapAnti.fun_cases)
variable (_ : type_of% @segEnd.eq_1) (_ : type_of% @segEnd.eq_def) (_ : type_of% @segEnd.eq_unfold)
variable (_ : type_of% @segEnd.fun_cases)
variable (_ : type_of% @SameSegOrderType.eq_1) (_ : type_of% @SameSegOrderType.eq_def)
variable (_ : type_of% @SameSegOrderType.eq_unfold) (_ : type_of% @SameSegOrderType.fun_cases)
variable (_ : type_of% @StructIso.eq_1) (_ : type_of% @StructIso.eq_def) (_ : type_of% @StructIso.eq_unfold)
variable (_ : type_of% @StructIso.fun_cases)
variable (_ : type_of% @StructDualIso.eq_1) (_ : type_of% @StructDualIso.eq_def)
variable (_ : type_of% @StructDualIso.eq_unfold) (_ : type_of% @StructDualIso.fun_cases)
variable (_ : type_of% @TowerStructIso.eq_1) (_ : type_of% @TowerStructIso.eq_def)
variable (_ : type_of% @TowerStructIso.eq_unfold) (_ : type_of% @TowerStructIso.fun_cases)
variable (_ : type_of% @TowerStructDualIso.eq_1) (_ : type_of% @TowerStructDualIso.eq_def)
variable (_ : type_of% @TowerStructDualIso.eq_unfold) (_ : type_of% @TowerStructDualIso.fun_cases)
variable (_ : type_of% @RRule.eq_1) (_ : type_of% @RRule.eq_def) (_ : type_of% @RRule.eq_unfold)
variable (_ : type_of% @RRule.fun_cases)
end ChanLab.Signal

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics
open Chan.Proofs.DirectionReadersStructure Chan.Proofs.SignalBasics
open Chan.Proofs.SecondPointCandidatesMirror
open ChanLab.Tower ChanLab.Signal

universe u v

@[expose] public section

export ChanLab.Signal (embOfAnti mapBarAnti segMapAnti altSeqMapAnti segEnd SameSegOrderType StructIso
  StructDualIso TowerStructIso TowerStructDualIso RRule segMapAnti_eq_mapEmb_dual map_segMapAnti_eq
  altSeqMapAnti_eq structIso_refl structIso_symm structIso_trans structDualIso_trans_iso common_seg_model
  sameSegOrderType_refl sameSegOrderType_symm sameSegOrderType_trans)

export ChanLab.Signal (embOfAnti.eq_1 embOfAnti.eq_def embOfAnti.eq_unfold embOfAnti.fun_cases)
export ChanLab.Signal (mapBarAnti.eq_1 mapBarAnti.eq_def mapBarAnti.eq_unfold mapBarAnti.fun_cases)
export ChanLab.Signal (segMapAnti.eq_1 segMapAnti.eq_def segMapAnti.eq_unfold segMapAnti.fun_cases)
export ChanLab.Signal (altSeqMapAnti.eq_1 altSeqMapAnti.eq_def altSeqMapAnti.eq_unfold
  altSeqMapAnti.fun_cases)
export ChanLab.Signal (segEnd.eq_1 segEnd.eq_def segEnd.eq_unfold segEnd.fun_cases)
export ChanLab.Signal (SameSegOrderType.eq_1 SameSegOrderType.eq_def SameSegOrderType.eq_unfold
  SameSegOrderType.fun_cases)
export ChanLab.Signal (StructIso.eq_1 StructIso.eq_def StructIso.eq_unfold StructIso.fun_cases)
export ChanLab.Signal (StructDualIso.eq_1 StructDualIso.eq_def StructDualIso.eq_unfold
  StructDualIso.fun_cases)
export ChanLab.Signal (TowerStructIso.eq_1 TowerStructIso.eq_def TowerStructIso.eq_unfold
  TowerStructIso.fun_cases)
export ChanLab.Signal (TowerStructDualIso.eq_1 TowerStructDualIso.eq_def TowerStructDualIso.eq_unfold
  TowerStructDualIso.fun_cases)
export ChanLab.Signal (RRule.eq_1 RRule.eq_def RRule.eq_unfold RRule.fun_cases)


/-- 成对保序嵌入分解关系（仿主线 `IsDualDecomp`）：两分解在层深、切点、观察起点、收笔方向上一致，
且段表、中枢与完成块逐项经 `OrderEmb f` 映射对应。 -/
structure IsEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (d : Decomposition A) (d' : Decomposition B) : Prop where
  depthEq : d'.depth = d.depth
  stepsEq : d'.steps = d.steps.map (Seg.mapEmb f)
  marksEq : d'.marks = d.marks
  originEq : d'.origin = d.origin
  centersEq : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f)
  completedEq : d'.ledger.completed.map (fun b => (b.first, b.stop, b.centers)) =
    d.ledger.completed.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f)))
  closingEq : ∀ i, d'.closingDir? i = d.closingDir? i

end

public section

/-! ## 贪心中枢与认证器在 `OrderEmb` 与 `dualSeg` 下的精确等变性 -/

private theorem canSeedCenter_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (s : Nat) :
    CanSeedCenter (xs.map (Seg.mapEmb f)) s = CanSeedCenter xs s := by
  have h1 := Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 (xs.map (Seg.mapEmb f)) s
  have h2 := Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 xs s
  have hw : (Center.window? (xs.map (Seg.mapEmb f)) s (s + 3)).isSome =
      (Center.window? xs s (s + 3)).isSome := by
    rw [window?_mapEmb, Option.isSome_map]
  cases hc1 : CanSeedCenter (xs.map (Seg.mapEmb f)) s <;> cases hc2 : CanSeedCenter xs s
  · rfl
  · exfalso
    have := h2.mp hc2
    rw [← hw] at this
    rw [h1.mpr this] at hc1; cases hc1
  · exfalso
    have := h1.mp hc1
    rw [hw] at this
    rw [h2.mpr this] at hc2; cases hc2
  · rfl

private theorem canSeedCenter_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (s : Nat) :
    CanSeedCenter (xs.map dualSeg) s = CanSeedCenter xs s := by
  have h1 := Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 (xs.map dualSeg) s
  have h2 := Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 xs s
  have hw : (Center.window? (xs.map dualSeg) s (s + 3)).isSome =
      (Center.window? xs s (s + 3)).isSome := by
    rw [window?_dual, Option.isSome_map]
  cases hc1 : CanSeedCenter (xs.map dualSeg) s <;> cases hc2 : CanSeedCenter xs s
  · rfl
  · exfalso
    have := h2.mp hc2
    rw [← hw] at this
    rw [h1.mpr this] at hc1; cases hc1
  · exfalso
    have := h1.mp hc1
    rw [hw] at this
    rw [h2.mpr this] at hc2; cases hc2
  · rfl

private theorem firstSeedIn_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (pos hi : Nat) :
    firstSeedIn (xs.map (Seg.mapEmb f)) pos hi = firstSeedIn xs pos hi := by
  unfold firstSeedIn
  split
  · congr 1
    funext s
    exact canSeedCenter_mapEmb f xs s
  · rfl

private theorem firstSeedIn_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (pos hi : Nat) :
    firstSeedIn (xs.map dualSeg) pos hi = firstSeedIn xs pos hi := by
  unfold firstSeedIn
  split
  · congr 1
    funext s
    exact canSeedCenter_dual xs s
  · rfl

private theorem centerStop_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (pol : CenterPolicy) (xs : List (Seg A)) (s hi : Nat) :
    centerStop pol (xs.map (Seg.mapEmb f)) s hi = centerStop pol xs s hi := by
  cases pol <;> simp [centerStop, extRun_mapEmb]

private theorem centerStop_dual {A : Type u} [LinearOrder A]
    (pol : CenterPolicy) (xs : List (Seg A)) (s hi : Nat) :
    centerStop pol (xs.map dualSeg) s hi = centerStop pol xs s hi := by
  cases pol <;> simp [centerStop, extRun_dual]

private theorem greedyCenters_unfold_none {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) (xs : List (Seg P)) (pos hi : Nat)
    (hfs : firstSeedIn xs pos hi = none) :
    greedyCenters pol xs pos hi = [] := by
  rw [greedyCenters]
  split
  · rfl
  · rename_i s hs; rw [hfs] at hs; cases hs

private theorem greedyCenters_unfold_some {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) (xs : List (Seg P)) (pos hi s : Nat)
    (hfs : firstSeedIn xs pos hi = some s) :
    greedyCenters pol xs pos hi =
      match Center.window? xs s (centerStop pol xs s hi) with
      | none => []
      | some z =>
        if pos < centerStop pol xs s hi then
          z :: greedyCenters pol xs (centerStop pol xs s hi) hi
        else [] := by
  rw [greedyCenters]
  split
  · rename_i hn; rw [hfs] at hn; cases hn
  · rename_i s2 hs2
    rw [hfs] at hs2
    injection hs2 with hEq
    subst hEq
    rfl

/-- 贪心中枢在严格保序嵌入下逐枢等变。 -/
theorem greedyCenters_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (pol : CenterPolicy) (xs : List (Seg A)) (pos hi : Nat) :
    greedyCenters pol (xs.map (Seg.mapEmb f)) pos hi =
      (greedyCenters pol xs pos hi).map (centerMapEmb f) := by
  cases hfs : firstSeedIn xs pos hi with
  | none =>
    have hfs' : firstSeedIn (xs.map (Seg.mapEmb f)) pos hi = none := by
      rw [firstSeedIn_mapEmb, hfs]
    rw [greedyCenters_unfold_none pol _ pos hi hfs', greedyCenters_unfold_none pol _ pos hi hfs]
    rfl
  | some s =>
    have hfs' : firstSeedIn (xs.map (Seg.mapEmb f)) pos hi = some s := by
      rw [firstSeedIn_mapEmb, hfs]
    have hinfo := firstSeedIn_some_info hfs
    rw [greedyCenters_unfold_some pol _ pos hi s hfs', greedyCenters_unfold_some pol _ pos hi s hfs,
        centerStop_mapEmb, window?_mapEmb]
    cases hw : Center.window? xs s (centerStop pol xs s hi) with
    | none => rfl
    | some z =>
      simp only [Option.map_some]
      by_cases hlt : pos < centerStop pol xs s hi
      · simp only [hlt, ↓reduceIte, List.map_cons]
        have _hdec : hi - centerStop pol xs s hi < hi - pos := by omega
        exact congrArg (centerMapEmb f z :: ·)
          (greedyCenters_mapEmb f pol xs (centerStop pol xs s hi) hi)
      · simp only [hlt, ↓reduceIte, List.map_nil]
termination_by hi - pos

/-- 贪心中枢在镜像对偶 `dualSeg` 下逐枢等变。 -/
theorem greedyCenters_dual {A : Type u} [LinearOrder A]
    (pol : CenterPolicy) (xs : List (Seg A)) (pos hi : Nat) :
    greedyCenters pol (xs.map dualSeg) pos hi =
      (greedyCenters pol xs pos hi).map Center.dual := by
  cases hfs : firstSeedIn xs pos hi with
  | none =>
    have hfs' : firstSeedIn (xs.map dualSeg) pos hi = none := by
      rw [firstSeedIn_dual, hfs]
    rw [greedyCenters_unfold_none pol _ pos hi hfs', greedyCenters_unfold_none pol _ pos hi hfs]
    rfl
  | some s =>
    have hfs' : firstSeedIn (xs.map dualSeg) pos hi = some s := by
      rw [firstSeedIn_dual, hfs]
    have hinfo := firstSeedIn_some_info hfs
    rw [greedyCenters_unfold_some pol _ pos hi s hfs', greedyCenters_unfold_some pol _ pos hi s hfs,
        centerStop_dual, window?_dual]
    cases hw : Center.window? xs s (centerStop pol xs s hi) with
    | none => rfl
    | some z =>
      simp only [Option.map_some]
      by_cases hlt : pos < centerStop pol xs s hi
      · simp only [hlt, ↓reduceIte, List.map_cons]
        have _hdec : hi - centerStop pol xs s hi < hi - pos := by omega
        exact congrArg (z.dual :: ·)
          (greedyCenters_dual pol xs (centerStop pol xs s hi) hi)
      · simp only [hlt, ↓reduceIte, List.map_nil]
termination_by hi - pos

private theorem mkFinishedList_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (pol : CenterPolicy) (xs : List (Seg A)) :
    ∀ (ps : List (Nat × Nat))
      (hps1 : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ xs.length)
      (hps2 : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ (xs.map (Seg.mapEmb f)).length),
      (mkFinishedList pol (xs.map (Seg.mapEmb f)) ps hps2).map (fun b => (b.first, b.stop, b.centers)) =
        (mkFinishedList pol xs ps hps1).map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f)))
  | [], _, _ => rfl
  | (a, b) :: rest, hps1, hps2 => by
    simp only [mkFinishedList, mkFinished, List.map_cons, List.cons.injEq, Prod.mk.injEq,
      true_and]
    exact ⟨greedyCenters_mapEmb f pol xs a b,
      mkFinishedList_mapEmb f pol xs rest _ _⟩

private theorem mkFinishedList_dual {A : Type u} [LinearOrder A]
    (pol : CenterPolicy) (xs : List (Seg A)) :
    ∀ (ps : List (Nat × Nat))
      (hps1 : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ xs.length)
      (hps2 : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ (xs.map dualSeg).length),
      (mkFinishedList pol (xs.map dualSeg) ps hps2).map (fun b => (b.first, b.stop, b.centers)) =
        (mkFinishedList pol xs ps hps1).map (fun b => (b.first, b.stop, b.centers.map Center.dual))
  | [], _, _ => rfl
  | (a, b) :: rest, hps1, hps2 => by
    simp only [mkFinishedList, mkFinished, List.map_cons, List.cons.injEq, Prod.mk.injEq,
      true_and]
    exact ⟨greedyCenters_dual pol xs a b,
      mkFinishedList_dual pol xs rest _ _⟩

private theorem flatMap_centers_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) {xs : List (Seg A)} {xs' : List (Seg B)}
    {bs : List (Finished xs)} {bs' : List (Finished xs')}
    (h : bs'.map (fun b => (b.first, b.stop, b.centers)) =
         bs.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f)))) :
    bs'.flatMap Finished.centers = (bs.flatMap Finished.centers).map (centerMapEmb f) := by
  induction bs generalizing bs' with
  | nil =>
    cases bs' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons b rest ih =>
    cases bs' with
    | nil => simp at h
    | cons b' rest' =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      simp only [List.flatMap_cons, List.map_append]
      rw [h.1.2.2, ih h.2]

private theorem flatMap_centers_dual {A : Type u} [LinearOrder A]
    {xs : List (Seg A)} {xs' : List (Seg (OrderDual A))}
    {bs : List (Finished xs)} {bs' : List (Finished xs')}
    (h : bs'.map (fun b => (b.first, b.stop, b.centers)) =
         bs.map (fun b => (b.first, b.stop, b.centers.map Center.dual))) :
    bs'.flatMap Finished.centers = (bs.flatMap Finished.centers).map Center.dual := by
  induction bs generalizing bs' with
  | nil =>
    cases bs' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons b rest ih =>
    cases bs' with
    | nil => simp at h
    | cons b' rest' =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      simp only [List.flatMap_cons, List.map_append]
      rw [h.1.2.2, ih h.2]

/-- 深度 0 分解在严格保序嵌入下产生 `IsEmbDecomp` 成对分解。 -/
theorem decompAtDepth0?_mapEmb_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (pol : CenterPolicy)
    (f : OrderEmb A B) (origin : Nat) (xs : List (Seg A)) :
    match decompAtDepth0? pol r origin xs, decompAtDepth0? pol r origin (xs.map (Seg.mapEmb f)) with
    | none, none => True
    | some d1, some d2 => IsEmbDecomp f d1 d2
    | _, _ => False := by
  have hrank : ∀ past i j, r.rank 0 (xs.map (Seg.mapEmb f)) past i j = r.rank 0 xs past i j := by
    intro p a b
    have h := hlaws 0 xs xs f p a b
    unfold checkStageInterfaceLaws at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2.1
  have hwalk : walkRow r 0 (xs.map (Seg.mapEmb f)) [] 0 = walkRow r 0 xs [] 0 :=
    walkRow_mapEmb hlaws 0 f xs [] 0
  unfold decompAtDepth0?
  dsimp only
  rw [hwalk]
  generalize hmarks : (0 :: walkRow r 0 xs [] 0) = marks
  unfold certifyStage
  have hlen : (xs.map (Seg.mapEmb f)).length = xs.length := List.length_map _
  by_cases hOrg : origin ≤ xs.length
  · have hOrg' : origin ≤ (xs.map (Seg.mapEmb f)).length := by omega
    rw [dite_eq_left hOrg, dite_eq_left hOrg']
    by_cases hValid : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ xs.length)
    · have hValid' : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ (xs.map (Seg.mapEmb f)).length) :=
        ⟨hValid.1, hValid.2.1, fun j hj => by rw [hlen]; exact hValid.2.2 j hj⟩
      rw [dite_eq_left hValid, dite_eq_left hValid']
      have hlegIff :
          (∀ p ∈ (marks.zip marks.tail).zipIdx,
            (r.rank 0 (xs.map (Seg.mapEmb f)) (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) ↔
          (∀ p ∈ (marks.zip marks.tail).zipIdx,
            (r.rank 0 xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) := by
        constructor <;> intro h p hp <;> [rw [← hrank]; rw [hrank]] <;> exact h p hp
      by_cases hLegal : ∀ p ∈ (marks.zip marks.tail).zipIdx,
          (r.rank 0 xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true
      · have hLegal' := hlegIff.mpr hLegal
        rw [dite_eq_left hLegal, dite_eq_left hLegal']
        dsimp only
        have hcomp := mkFinishedList_mapEmb f pol xs (marks.zip marks.tail)
          (zip_tail_bounds hValid.2.1 hValid.2.2) (zip_tail_bounds hValid'.2.1 hValid'.2.2)
        refine ⟨rfl, rfl, rfl, rfl, ?_, hcomp, ?_⟩
        · change (mkFinishedList pol (xs.map (Seg.mapEmb f)) (marks.zip marks.tail) _).flatMap Finished.centers ++
              greedyCenters pol (xs.map (Seg.mapEmb f)) (marks.getLast hValid'.1) (xs.map (Seg.mapEmb f)).length =
            ((mkFinishedList pol xs (marks.zip marks.tail) _).flatMap Finished.centers ++
              greedyCenters pol xs (marks.getLast hValid.1) xs.length).map (centerMapEmb f)
          rw [List.map_append, flatMap_centers_mapEmb f hcomp]
          congr 1
          rw [greedyCenters_mapEmb]
          exact congrArg (List.map (centerMapEmb f)) (congrArg (greedyCenters pol xs (marks.getLast hValid.1)) hlen)
        · intro i
          simp only [List.getElem?_map, Option.map_map]
          rfl
      · have hLegal' : ¬ (∀ p ∈ (marks.zip marks.tail).zipIdx,
            (r.rank 0 (xs.map (Seg.mapEmb f)) (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) :=
          fun hc => hLegal (hlegIff.mp hc)
        rw [dite_eq_right hLegal, dite_eq_right hLegal']
        trivial
    · have hValid' : ¬ (marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ (xs.map (Seg.mapEmb f)).length)) := by
        intro hc; exact hValid ⟨hc.1, hc.2.1, fun j hj => by have := hc.2.2 j hj; omega⟩
      rw [dite_eq_right hValid, dite_eq_right hValid']
      trivial
  · have hOrg' : ¬ origin ≤ (xs.map (Seg.mapEmb f)).length := by omega
    rw [dite_eq_right hOrg, dite_eq_right hOrg']
    trivial

/-- 深度 0 分解在镜像对偶 `dualSeg` 下产生主线 `IsDualDecomp` 成对分解。 -/
theorem decompAtDepth0?_dual_isDualDecomp {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (pol : CenterPolicy)
    (origin : Nat) (xs : List (Seg A)) :
    match decompAtDepth0? pol r origin xs, decompAtDepth0? pol r origin (xs.map dualSeg) with
    | none, none => True
    | some d1, some d2 => IsDualDecomp d1 d2
    | _, _ => False := by
  have hrank : ∀ past i j, r.rank 0 (xs.map dualSeg) past i j = r.rank 0 xs past i j := by
    intro p a b
    have h := hlaws 0 xs xs ⟨id, fun _ _ => Iff.rfl⟩ p a b
    unfold checkStageInterfaceLaws at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2.1
  have hwalk : walkRow r 0 (xs.map dualSeg) [] 0 = walkRow r 0 xs [] 0 :=
    walkRow_map_invariant dualSeg 0 xs hrank [] 0
  unfold decompAtDepth0?
  dsimp only
  rw [hwalk]
  generalize hmarks : (0 :: walkRow r 0 xs [] 0) = marks
  unfold certifyStage
  have hlen : (xs.map dualSeg).length = xs.length := List.length_map _
  by_cases hOrg : origin ≤ xs.length
  · have hOrg' : origin ≤ (xs.map dualSeg).length := by omega
    rw [dite_eq_left hOrg, dite_eq_left hOrg']
    by_cases hValid : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ xs.length)
    · have hValid' : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ (xs.map dualSeg).length) :=
        ⟨hValid.1, hValid.2.1, fun j hj => by rw [hlen]; exact hValid.2.2 j hj⟩
      rw [dite_eq_left hValid, dite_eq_left hValid']
      have hlegIff :
          (∀ p ∈ (marks.zip marks.tail).zipIdx,
            (r.rank 0 (xs.map dualSeg) (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) ↔
          (∀ p ∈ (marks.zip marks.tail).zipIdx,
            (r.rank 0 xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) := by
        constructor <;> intro h p hp <;> [rw [← hrank]; rw [hrank]] <;> exact h p hp
      by_cases hLegal : ∀ p ∈ (marks.zip marks.tail).zipIdx,
          (r.rank 0 xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true
      · have hLegal' := hlegIff.mpr hLegal
        rw [dite_eq_left hLegal, dite_eq_left hLegal']
        dsimp only
        have hcomp := mkFinishedList_dual pol xs (marks.zip marks.tail)
          (zip_tail_bounds hValid.2.1 hValid.2.2) (zip_tail_bounds hValid'.2.1 hValid'.2.2)
        refine ⟨rfl, rfl, rfl, rfl, ?_, hcomp, ?_⟩
        · change (mkFinishedList pol (xs.map dualSeg) (marks.zip marks.tail) _).flatMap Finished.centers ++
              greedyCenters pol (xs.map dualSeg) (marks.getLast hValid'.1) (xs.map dualSeg).length =
            ((mkFinishedList pol xs (marks.zip marks.tail) _).flatMap Finished.centers ++
              greedyCenters pol xs (marks.getLast hValid.1) xs.length).map Center.dual
          rw [List.map_append, flatMap_centers_dual hcomp]
          congr 1
          rw [greedyCenters_dual]
          exact congrArg (List.map Center.dual) (congrArg (greedyCenters pol xs (marks.getLast hValid.1)) hlen)
        · intro i
          simp only [List.getElem?_map, Option.map_map]
          rfl
      · have hLegal' : ¬ (∀ p ∈ (marks.zip marks.tail).zipIdx,
            (r.rank 0 (xs.map dualSeg) (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) :=
          fun hc => hLegal (hlegIff.mp hc)
        rw [dite_eq_right hLegal, dite_eq_right hLegal']
        trivial
    · have hValid' : ¬ (marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ (xs.map dualSeg).length)) := by
        intro hc; exact hValid ⟨hc.1, hc.2.1, fun j hj => by have := hc.2.2 j hj; omega⟩
      rw [dite_eq_right hValid, dite_eq_right hValid']
      trivial
  · have hOrg' : ¬ origin ≤ (xs.map dualSeg).length := by omega
    rw [dite_eq_right hOrg, dite_eq_right hOrg']
    trivial

/-! ## `IsEmbDecomp` 下的阶段与全部买卖点不变性 -/

private theorem ahead_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (side : Dir) (x y : A) :
    ahead side (f.apply x) (f.apply y) = ahead side x y := by
  cases side <;> simp [ahead, emb_lt_iff]

private theorem edge_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (side : Dir) (b : Bar A) :
    edge side (mapBarEmb f b) = f.apply (edge side b) := by
  cases side <;> rfl

private theorem embDecomp_prices? {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (i : Nat) :
    d'.prices? i = (d.prices? i).map (fun p => (f.apply p.1, f.apply p.2)) := by
  unfold Decomposition.prices?
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  by_cases hi : i < d.steps.length
  · have hi' : i < d'.steps.length := by omega
    simp only [hi, hi', ↓reduceDIte, Option.map_some]
    have hbd := (d.ledger.price ⟨i, hi⟩).bound
    have hbd' := (d'.ledger.price ⟨i, hi'⟩).bound
    have hget : d'.steps[i]'hi' = Seg.mapEmb f (d.steps[i]'hi) := by
      simp [h.stepsEq]
    rw [hbd.1, hbd.2, hbd'.1, hbd'.2, hget]
    rfl
  · have hi' : ¬ i < d'.steps.length := by omega
    simp [hi, hi']

private theorem embDecomp_recent {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (since cut : Nat) :
    d'.recent since cut = (d.recent since cut).map (centerMapEmb f) := by
  unfold Decomposition.recent
  rw [h.centersEq, List.filter_map]
  have hcomp : (fun z : Center B => decide (since ≤ z.start ∧ z.start + 3 ≤ cut)) ∘ centerMapEmb f =
      (fun z : Center A => decide (since ≤ z.start ∧ z.start + 3 ≤ cut)) := by
    funext z; rfl
  rw [hcomp, List.getLast?_map]

/-- 成对保序嵌入分解下，阶段 `phaseAt` 逐切点不变。 -/
theorem phaseAt_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    phaseAt d' cut = phaseAt d cut := by
  unfold phaseAt
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  rw [h.originEq, hlen, embDecomp_recent h]
  split
  · rfl
  · cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      simp only [Option.map_some, centerMapEmb_stop]
      split
      · rfl
      · rw [h.stepsEq, List.getElem?_map]
        cases d.steps[cut - 1]? with
        | none => rfl
        | some s =>
          simp only [Option.map_some]
          have heq : (centerMapEmb f z).extendsWith (Seg.mapEmb f s) ↔ z.extendsWith s := by
            simp only [Center.extendsWith, centerMapEmb_core, Seg.mapEmb]
            exact mapBarEmb_overlaps f z.core s.range
          by_cases he : z.extendsWith s
          · simp [he, heq.mpr he]
          · simp [he, show ¬ (centerMapEmb f z).extendsWith (Seg.mapEmb f s) from fun hc => he (heq.mp hc)]

/-- 成对保序嵌入分解下，`thirdGeometry` 逐切点不变。 -/
theorem thirdGeometry_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (side : Dir) (cut : Nat) :
    thirdGeometry d' side cut = thirdGeometry d side cut := by
  unfold thirdGeometry
  by_cases hlt : cut < 2
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, h.originEq, embDecomp_recent h, embDecomp_prices? h]
    cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      cases d.prices? (cut - 2) with
      | none => rfl
      | some pr =>
        rcases pr with ⟨entry, ex⟩
        simp only [Option.map_some, h.stepsEq, centerMapEmb_stop, thirdAt_mapEmb]
        congr 1
        by_cases hstop : (cut - 2 == z.stop) = true
        · simp [hstop]
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
          have hex : (d.steps.map (Seg.mapEmb f)).extract (centerMapEmb f z).start (cut - 2) =
              (d.steps.extract z.start (cut - 2)).map (Seg.mapEmb f) := by
            simp [List.extract, centerMapEmb_start]
          rw [h.stepsEq, hex]
          cases d.steps.extract z.start (cut - 2) with
          | nil => rfl
          | cons a prior =>
            simp only [List.map_cons, List.map_map]
            have hmap : (Seg.range ∘ Seg.mapEmb f : Seg A → Bar B) =
                mapBarEmb f ∘ Seg.range := by
              funext s; rfl
            have hhull : hullInterval (Seg.mapEmb f a).range (prior.map (Seg.range ∘ Seg.mapEmb f)) =
                mapBarEmb f (hullInterval a.range (prior.map Seg.range)) := by
              rw [hmap, ← List.map_map]
              exact mapBarEmb_hullInterval f a.range (prior.map Seg.range)
            rw [hhull]
            simp only [mapBarEmb, f.le_iff]

/-- 成对保序嵌入分解下，`thirdPoint` 逐切点不变。 -/
theorem thirdPoint_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (side : Dir) (cut : Nat) :
    thirdPoint d' side cut = thirdPoint d side cut := by
  unfold thirdPoint
  rw [thirdGeometry_of_isEmbDecomp h side cut, phaseAt_of_isEmbDecomp h cut, phaseAt_of_isEmbDecomp h (cut - 2)]

/-- 成对保序嵌入分解下，`oscillationPoint` 逐切点不变。 -/
theorem oscillationPoint_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (side : Dir) (cut : Nat) :
    oscillationPoint d' side cut = oscillationPoint d side cut := by
  unfold oscillationPoint
  rw [phaseAt_of_isEmbDecomp h cut, h.originEq, embDecomp_recent h, h.stepsEq,
      List.getElem?_map, embDecomp_prices? h]
  cases d.recent d.origin cut with
  | none => rfl
  | some z =>
    cases d.steps[cut - 1]? with
    | none => rfl
    | some a =>
      cases d.prices? (cut - 1) with
      | none => rfl
      | some pr =>
        rcases pr with ⟨_, p⟩
        simp only [Option.map_some, centerMapEmb_core, edge_mapEmb, ahead_mapEmb, Center.extendsWith]
        have hdir : (Seg.mapEmb f a).dir = a.dir := rfl
        have hrng : (Seg.mapEmb f a).range = mapBarEmb f a.range := rfl
        rw [hdir, hrng]
        have hov : (a.dir = side.flip ∧ overlaps (mapBarEmb f z.core) (mapBarEmb f a.range)) ↔
            (a.dir = side.flip ∧ overlaps z.core a.range) :=
          and_congr Iff.rfl (mapBarEmb_overlaps f z.core a.range)
        rw [decide_eq_decide.mpr hov]

/-- 成对保序嵌入分解下，确认版震荡买/卖点逐切点不变。 -/
theorem isConfirmedOscillation_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    isConfirmedOscillationBuy d' cut = isConfirmedOscillationBuy d cut ∧
    isConfirmedOscillationSell d' cut = isConfirmedOscillationSell d cut := by
  have hstep : ∀ side, (d'.steps[cut]?).any (fun s => s.dir == side) =
      (d.steps[cut]?).any (fun s => s.dir == side) := by
    intro side
    rw [h.stepsEq, List.getElem?_map]
    cases d.steps[cut]? <;> rfl
  unfold isConfirmedOscillationBuy isConfirmedOscillationSell isOscillationBuy isOscillationSell
  exact ⟨congrArg₂ (· && ·) (oscillationPoint_of_isEmbDecomp h .up cut) (hstep .up),
         congrArg₂ (· && ·) (oscillationPoint_of_isEmbDecomp h .down cut) (hstep .down)⟩

private theorem classifyTrend_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) {xs : List (Seg A)} {xs' : List (Seg B)}
    (b : Finished xs) (b' : Finished xs')
    (hcs : b'.centers = b.centers.map (centerMapEmb f)) :
    classifyTrend b' = classifyTrend b := by
  unfold classifyTrend
  rw [hcs]
  cases hbc : b.centers with
  | nil => rfl
  | cons c1 rest =>
    cases rest with
    | nil => rfl
    | cons c2 rest2 =>
      let pairs := (c1 :: c2 :: rest2).zip (c2 :: rest2)
      let pairs' := (centerMapEmb f c1 :: centerMapEmb f c2 :: rest2.map (centerMapEmb f)).zip
        (centerMapEmb f c2 :: rest2.map (centerMapEmb f))
      have hzip : pairs' = pairs.map (fun p => (centerMapEmb f p.1, centerMapEmb f p.2)) := by
        show (List.map (centerMapEmb f) (c1 :: c2 :: rest2)).zip
          (List.map (centerMapEmb f) (c2 :: rest2)) = _
        exact List.zip_map
      have hallUp : pairs'.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) =
          pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) := by
        rw [hzip, List.all_map]
        congr 1; funext p
        simp only [Function.comp_apply, zZone_mapEmb, coreHullMapEmb]
        exact decide_eq_decide.mpr (mapBarEmb_gapUp f p.1.zZone.hull p.2.zZone.hull)
      have hallDn : pairs'.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) =
          pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) := by
        rw [hzip, List.all_map]
        congr 1; funext p
        simp only [Function.comp_apply, zZone_mapEmb, coreHullMapEmb]
        exact decide_eq_decide.mpr (mapBarEmb_gapDown f p.1.zZone.hull p.2.zZone.hull)
      change (if (pairs'.all fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) = true then some TrendKind.uptrend
              else if (pairs'.all fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = true then some TrendKind.downtrend
              else none) =
             (if (pairs.all fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) = true then some TrendKind.uptrend
              else if (pairs.all fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = true then some TrendKind.downtrend
              else none)
      rw [hallUp, hallDn]

/-- 成对保序嵌入分解下，在对应保序力度判定 `hj` 配合时，一类点 `firstPoint` 逐切点不变。 -/
theorem firstPoint_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') {jA : StrengthJudge A} {jB : StrengthJudge B}
    (hj : ∀ z i k, jB d' (centerMapEmb f z) i k = jA d z i k)
    (side : Dir) (cut : Nat) :
    firstPoint d' jB side cut = firstPoint d jA side cut := by
  unfold firstPoint
  dsimp only
  rw [h.originEq, phaseAt_of_isEmbDecomp h cut]
  congr 1
  have haux : ∀ (bs : List (Finished d.steps)) (bs' : List (Finished d'.steps)),
      bs'.map (fun b => (b.first, b.stop, b.centers)) =
        bs.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f))) →
      bs'.any (fun b =>
        decide (b.stop = cut ∧ classifyTrend b = some (match side with | .up => .downtrend | .down => .uptrend)) &&
          match b.centers.reverse, d'.closingDir? (cut - 1), d'.prices? (cut - 1) with
          | z :: prev :: _, some closing, some (_, lastPrice) =>
            decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
              firstExit z side.flip lastPrice &&
              (List.range (z.start - prev.stop)).any fun n =>
                let i := prev.stop + n
                (d'.steps[i]?).any fun connector =>
                  decide (connector.dir = closing) && jB d' z i (cut - 1)
          | _, _, _ => false) =
      bs.any (fun b =>
        decide (b.stop = cut ∧ classifyTrend b = some (match side with | .up => .downtrend | .down => .uptrend)) &&
          match b.centers.reverse, d.closingDir? (cut - 1), d.prices? (cut - 1) with
          | z :: prev :: _, some closing, some (_, lastPrice) =>
            decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
              firstExit z side.flip lastPrice &&
              (List.range (z.start - prev.stop)).any fun n =>
                let i := prev.stop + n
                (d.steps[i]?).any fun connector =>
                  decide (connector.dir = closing) && jA d z i (cut - 1)
          | _, _, _ => false) := by
    intro bs
    induction bs with
    | nil =>
      intro bs' hmap
      cases bs' with
      | nil => rfl
      | cons _ _ => simp at hmap
    | cons b rest ih =>
      intro bs' hmap
      cases bs' with
      | nil => simp at hmap
      | cons b' rest' =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨⟨_, hstop, hcs⟩, hrest⟩
        simp only [List.any_cons]
        congr 1
        · rw [hstop, classifyTrend_mapEmb f b b' hcs, hcs, ← List.map_reverse,
              h.closingEq, embDecomp_prices? h]
          congr 1
          cases b.centers.reverse with
          | nil => rfl
          | cons z tl =>
            cases tl with
            | nil => rfl
            | cons prev restC =>
              cases d.closingDir? (cut - 1) with
              | none => rfl
              | some closing =>
                cases d.prices? (cut - 1) with
                | none => rfl
                | some pr =>
                  rcases pr with ⟨_, lastPrice⟩
                  simp only [List.map_cons, Option.map_some, centerMapEmb_stop, centerMapEmb_start,
                    firstExit, centerMapEmb_core, edge_mapEmb, ahead_mapEmb]
                  congr 1
                  congr 1; funext n
                  rw [h.stepsEq, List.getElem?_map]
                  cases d.steps[prev.stop + n]? with
                  | none => rfl
                  | some conn =>
                    simp only [Option.map_some, Option.any_some]
                    have hd : (Seg.mapEmb f conn).dir = conn.dir := rfl
                    rw [hd, hj z (prev.stop + n) (cut - 1)]
        · exact ih rest' hrest
  exact haux d.ledger.completed d'.ledger.completed h.completedEq

/-- 成对保序嵌入分解下，在对应保序力度判定 `hj` 配合时，二类点强弱分级 `secondStrength?` 逐切点不变（宇宙 0）。 -/
theorem secondStrength?_of_isEmbDecomp {A B : Type} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') {jA : StrengthJudge A} {jB : StrengthJudge B}
    (hj : ∀ z i k, jB d' (centerMapEmb f z) i k = jA d z i k)
    (side : Dir) (cut : Nat) :
    secondStrength? d' jB side cut = secondStrength? d jA side cut := by
  unfold secondStrength?
  rw [firstPoint_of_isEmbDecomp h hj side (cut - 2), phaseAt_of_isEmbDecomp h cut]
  split
  · rfl
  · rw [h.stepsEq, List.getElem?_map, List.getElem?_map, embDecomp_prices? h, embDecomp_prices? h,
        embDecomp_recent h]
    cases d.steps[cut - 2]? with
    | none => rfl
    | some reb =>
      cases d.steps[cut - 1]? with
      | none => rfl
      | some tst =>
        cases d.prices? (cut - 3) with
        | none => rfl
        | some pr1 =>
          cases d.prices? (cut - 1) with
          | none => rfl
          | some pr2 =>
            cases d.recent 0 (cut - 2) with
            | none => rfl
            | some z =>
              rcases pr1 with ⟨_, p1⟩
              rcases pr2 with ⟨_, p2⟩
              simp only [Option.map_some, bind, Option.bind, centerMapEmb_core, Seg.mapEmb,
                edge_mapEmb, ahead_mapEmb]

/-! ## `OrderEmb` 与 `StrictAnti` 导出结构同构与对偶同构主定理 -/

/-- **保序嵌入结构同构主定理**：对任意满足主线 `InterfaceLaws` 的块规则 `r` 与严格保序嵌入 `f`，
原段列 `xs` 与像段列 `xs.map (Seg.mapEmb f)` 满足完整的深度 0 结构同构 `StructIso`。 -/
theorem structIso_of_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (f : OrderEmb A B) (xs : List (Seg A)) :
    StructIso r xs (xs.map (Seg.mapEmb f)) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [List.getElem?_map, Option.map_map]
    rfl
  · intro k past i; exact (walkRow_mapEmb hlaws k f xs past i).symm
  · intro k; exact (confirmedRow_mapEmb hlaws k f xs).symm
  · intro s j; rw [window?_mapEmb, Option.isSome_map]
  · intro pol pos hi
    rw [greedyCenters_mapEmb, List.map_map]
    congr 1; funext z
    simp [centerMapEmb_start, centerMapEmb_stop]
  · intro pol origin
    have h := decompAtDepth0?_mapEmb_isEmbDecomp hlaws pol f origin xs
    cases h1 : decompAtDepth0? pol r origin xs with
    | none =>
      cases h2 : decompAtDepth0? pol r origin (xs.map (Seg.mapEmb f)) with
      | none => trivial
      | some _ => simp only [h1, h2] at h
    | some d1 =>
      cases h2 : decompAtDepth0? pol r origin (xs.map (Seg.mapEmb f)) with
      | none => simp only [h1, h2] at h
      | some d2 =>
        simp only [h1, h2] at h
        intro cut side
        have hosc := isConfirmedOscillation_of_isEmbDecomp h cut
        refine ⟨(phaseAt_of_isEmbDecomp h cut).symm,
          (thirdGeometry_of_isEmbDecomp h side cut).symm,
          (thirdPoint_of_isEmbDecomp h side cut).symm,
          ?_, ?_, ?_, ?_,
          (oscillationPoint_of_isEmbDecomp h side cut).symm,
          (oscillationPoint_of_isEmbDecomp h .up cut).symm,
          (oscillationPoint_of_isEmbDecomp h .down cut).symm,
          hosc.1.symm, hosc.2.symm⟩
        · unfold isThirdBuy; rw [h.depthEq, thirdPoint_of_isEmbDecomp h .up cut]
        · unfold isThirdSell; rw [h.depthEq, thirdPoint_of_isEmbDecomp h .down cut]
        · unfold isPseudoThirdBuy; rw [h.depthEq, thirdPoint_of_isEmbDecomp h .up cut]
        · unfold isPseudoThirdSell; rw [h.depthEq, thirdPoint_of_isEmbDecomp h .down cut]

/-- **保序嵌入整塔结构同构主定理**。 -/
theorem towerStructIso_of_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (f : OrderEmb A B) (base : AltSeq A) :
    TowerStructIso r dir base (base.mapEmb f) :=
  ⟨structIso_of_mapEmb hlaws f base.items, (canonicalCuts_mapEmb hlaws dir f base).symm⟩

/-- **镜像对偶结构对偶同构主定理**：`xs` 与 `xs.map dualSeg` 满足 `StructDualIso`（买点对卖点）。 -/
theorem structDualIso_of_dual {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (xs : List (Seg A)) :
    StructDualIso r xs (xs.map dualSeg) := by
  have hrank : ∀ k past i j, r.rank k (xs.map dualSeg) past i j = r.rank k xs past i j := by
    intro k p a b
    have h := hlaws k xs xs ⟨id, fun _ _ => Iff.rfl⟩ p a b
    unfold checkStageInterfaceLaws at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2.1
  have hconf : ∀ k past i j, r.confirmed k (xs.map dualSeg) past i j = r.confirmed k xs past i j := by
    intro k p a b
    have h := hlaws k xs xs ⟨id, fun _ _ => Iff.rfl⟩ p a b
    unfold checkStageInterfaceLaws at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2.2
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [List.getElem?_map, Option.map_map, Option.map_map]
    rfl
  · intro k past i; exact walkRow_map_invariant dualSeg k xs (hrank k) past i
  · intro k; exact confirmedWalk_map_invariant dualSeg k xs (hrank k) (hconf k) [] 0
  · intro s j; rw [window?_dual, Option.isSome_map]
  · intro pol pos hi
    rw [greedyCenters_dual, List.map_map]
    congr 1; funext z
    simp [dual_start, dual_stop]
  · intro pol origin
    have h := decompAtDepth0?_dual_isDualDecomp hlaws pol origin xs
    cases h1 : decompAtDepth0? pol r origin xs with
    | none =>
      cases h2 : decompAtDepth0? pol r origin (xs.map dualSeg) with
      | none => trivial
      | some _ => simp only [h1, h2] at h
    | some d1 =>
      cases h2 : decompAtDepth0? pol r origin (xs.map dualSeg) with
      | none => simp only [h1, h2] at h
      | some d2 =>
        simp only [h1, h2] at h
        intro cut side
        have hphase : phaseAt d2 cut = phaseAt d1 cut := by
          unfold phaseAt
          have hlen : d2.steps.length = d1.steps.length := by rw [h.stepsEq, List.length_map]
          have hrec : d2.recent d1.origin cut = (d1.recent d1.origin cut).map Center.dual := by
            unfold Decomposition.recent
            rw [h.centersEq, List.filter_map]
            have hc : (fun z : Center (OrderDual A) => decide (d1.origin ≤ z.start ∧ z.start + 3 ≤ cut)) ∘ Center.dual =
                (fun z : Center A => decide (d1.origin ≤ z.start ∧ z.start + 3 ≤ cut)) := by funext z; rfl
            rw [hc, List.getLast?_map]
          rw [h.originEq, hlen, hrec]
          split
          · rfl
          · cases d1.recent d1.origin cut with
            | none => rfl
            | some z =>
              simp only [Option.map_some, dual_stop]
              split
              · rfl
              · rw [h.stepsEq, List.getElem?_map]
                cases d1.steps[cut - 1]? with
                | none => rfl
                | some s =>
                  simp only [Option.map_some]
                  by_cases he : z.extendsWith s
                  · simp [he, (Chan.Proofs.CenterBasics.extendsWith_dual z s).mpr he]
                  · simp [he, show ¬ z.dual.extendsWith (dualSeg s) from fun hc =>
                      he ((Chan.Proofs.CenterBasics.extendsWith_dual z s).mp hc)]
        have hoscSide : oscillationPoint d2 side.flip cut = oscillationPoint d1 side cut := by
          rw [← Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq,
              ← Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq]
          exact oscillationPointWith_mirror readOpen_mirror h side cut
        have htb := isThirdBuy_mirror h cut
        have hptb := isPseudoThirdBuy_mirror h cut
        have hco := isConfirmedOscillation_mirror h cut
        refine ⟨hphase, thirdGeometry_mirror h side cut, thirdPoint_mirror h side cut,
          htb.1, htb.2, hptb.1, hptb.2, hoscSide, ?_, ?_, hco.1, hco.2⟩
        · simpa [isOscillationSell, isOscillationBuy, Dir.flip] using
            (by rw [← Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq,
                    ← Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq];
                exact oscillationPointWith_mirror readOpen_mirror h .up cut)
        · simpa [isOscillationSell, isOscillationBuy, Dir.flip] using
            (by rw [← Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq,
                    ← Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq];
                exact oscillationPointWith_mirror readOpen_mirror h .down cut)

/-- **严格单调减变换结构对偶同构主定理**：任意严格单调减映射 `g : A → B` 使 `xs` 与
`xs.map (segMapAnti g hg)` 满足 `StructDualIso`（切点、中枢下标、阶段相同，买点对卖点）。 -/
theorem structDualIso_of_mapAnti {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (g : A → B) (hg : StrictAnti g) (xs : List (Seg A)) :
    StructDualIso r xs (xs.map (segMapAnti g hg)) := by
  rw [map_segMapAnti_eq g hg xs]
  exact structDualIso_trans_iso (structDualIso_of_dual hlaws xs)
    (structIso_of_mapEmb hlaws (embOfAnti g hg) (xs.map dualSeg))

/-- **严格单调减变换整塔结构对偶同构主定理**。 -/
theorem towerStructDualIso_of_mapAnti {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (g : A → B) (hg : StrictAnti g) (base : AltSeq A) :
    TowerStructDualIso r dir base (altSeqMapAnti g hg base) := by
  refine ⟨structDualIso_of_mapAnti hlaws g hg base.items, ?_⟩
  rw [altSeqMapAnti_eq g hg base, canonicalCuts_mapEmb hlaws dir (embOfAnti g hg) (dualAltSeq base),
      canonicalCuts_dual hlaws dir base]

/-- 宇宙提升辅助嵌入：将 `Fin m` 提升到任意宇宙 `ULift.{u} (Fin m)` 的保序嵌入。 -/
private def embULift {A : Type u} [LinearOrder A] {m : Nat} (f : OrderEmb (Fin m) A) :
    OrderEmb (ULift.{u} (Fin m)) A :=
  ⟨fun x => f.apply x.down, fun a b => f.le_iff a.down b.down⟩

private def segULift {m : Nat} (s : Seg (Fin m)) : Seg (ULift.{u} (Fin m)) :=
  ⟨s.dir, ⟨ULift.up s.range.lo, ULift.up s.range.hi, s.range.ordered⟩, s.source,
    ULift.up s.entry, ULift.up s.exit, s.entryInside, s.exitInside⟩

private theorem map_segULift_emb {A : Type u} [LinearOrder A] {m : Nat}
    (f : OrderEmb (Fin m) A) (cs : List (Seg (Fin m))) :
    (cs.map (segULift.{u})).map (Seg.mapEmb (embULift f)) = cs.map (Seg.mapEmb f) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  cases s with | mk d r sp en ex he hx =>
  cases r
  rfl

/-- **原 P4 主定理（序型相同蕴含结构同构）**：在任意宇宙 `u` 与任意满足 `InterfaceLaws` 的规则 `r` 下，
若两条段列端点序型相同（`SameSegOrderType xs ys`），则它们在全部切点、中枢、阶段与纯序买卖点上完全同构。 -/
theorem structIso_of_sameSegOrderType {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    {xs : List (Seg A)} {ys : List (Seg B)} (h : SameSegOrderType xs ys) :
    StructIso r xs ys := by
  obtain ⟨m, _, cs, ⟨f, hf⟩, ⟨g, hg⟩⟩ := common_seg_model.mp h
  let csU : List (Seg (ULift.{u} (Fin m))) := cs.map segULift
  have hfU : csU.map (Seg.mapEmb (embULift f)) = xs := by
    rw [map_segULift_emb]; exact hf
  have hgU : csU.map (Seg.mapEmb (embULift g)) = ys := by
    rw [map_segULift_emb]; exact hg
  have h1 := structIso_of_mapEmb hlaws (embULift f) csU
  have h2 := structIso_of_mapEmb hlaws (embULift g) csU
  rw [hfU] at h1
  rw [hgU] at h2
  exact structIso_trans (structIso_symm h1) h2

/-- **整塔版（序型相同蕴含整塔结构同构）**：两条交替段列 `AltSeq` 若端点序型相同，则整塔切点 `canonicalCuts` 也相同。 -/
theorem towerStructIso_of_sameSegOrderType {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    {xs : AltSeq A} {ys : AltSeq B} (h : SameSegOrderType xs.items ys.items) :
    TowerStructIso r dir xs ys := by
  refine ⟨structIso_of_sameSegOrderType hlaws h, ?_⟩
  obtain ⟨m, _, cs, ⟨f, hf⟩, ⟨g, hg⟩⟩ := common_seg_model.mp h
  let csU : List (Seg (ULift.{u} (Fin m))) := cs.map segULift
  have hfU : csU.map (Seg.mapEmb (embULift f)) = xs.items := by
    rw [map_segULift_emb]; exact hf
  have hgU : csU.map (Seg.mapEmb (embULift g)) = ys.items := by
    rw [map_segULift_emb]; exact hg
  have halt : csU.IsChain (fun a b => a.dir ≠ b.dir) := by
    have hx := xs.alternating
    rw [← hfU] at hx
    have haux : ∀ (l : List (Seg (ULift.{u} (Fin m)))),
        (l.map (Seg.mapEmb (embULift f))).IsChain (fun a b => a.dir ≠ b.dir) →
        l.IsChain (fun a b => a.dir ≠ b.dir) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        cases tl with
        | nil => intro _; simp
        | cons b tl2 =>
          intro hch
          simp only [List.map_cons, List.isChain_cons_cons] at hch ⊢
          exact ⟨hch.1, ih hch.2⟩
    exact haux csU hx
  let baseU : AltSeq (ULift.{u} (Fin m)) := ⟨csU, halt⟩
  have hbx : baseU.mapEmb (embULift f) = xs := by
    cases xs; simp [AltSeq.mapEmb, baseU, hfU]
  have hby : baseU.mapEmb (embULift g) = ys := by
    cases ys; simp [AltSeq.mapEmb, baseU, hgU]
  have hc1 := canonicalCuts_mapEmb hlaws dir (embULift f) baseU
  have hc2 := canonicalCuts_mapEmb hlaws dir (embULift g) baseU
  rw [hbx] at hc1
  rw [hby] at hc2
  exact hc1.trans hc2.symm

/-- 默认九段规则实例推论：序型相同蕴含默认九段规则整塔结构同构。 -/
theorem towerStructIso_carry_default_of_sameSegOrderType {A B : Type u}
    [LinearOrder A] [LinearOrder B] (dir : CoarseDirPolicy)
    {xs : AltSeq A} {ys : AltSeq B} (h : SameSegOrderType xs.items ys.items) :
    TowerStructIso RRule dir xs ys :=
  towerStructIso_of_sameSegOrderType carryNine_default_interfaceLaws dir h

end

end ChanLab.Option.Ratio
