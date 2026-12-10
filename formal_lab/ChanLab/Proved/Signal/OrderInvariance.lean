module

public import ChanLab.Proved.Base.OrderInvariance
public import ChanLab.Proved.Tower.RowInvariance
public import ChanLab.Proved.Signal.Certifier
public import Chan.Proofs.DirectionReadersStructure
public import Chan.Proofs.SignalBasics
public import Chan.Proofs.SecondPointCandidatesMirror
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.SymmetryBasics

/-!
# 信号层与下单位置的严格保序不变性、序对偶镜像与公共序型一致性

本模块把 `ChanLab.Proved.Base.OrderInvariance`（K 线至线段基底）与 `ChanLab.Proved.Tower.Invariance`
（规范级别塔）推进到认证器 `certifyStage`、任意深度分解 `decompAtDepth?`、阶段 `phaseAt`、
全部纯序买卖点（三买、三卖、类三买、类三卖、震荡买、震荡卖、确认震荡买、确认震荡卖）、
带力度判据的一二类买卖点，以及 K5 的落单原始 K 线下标（`orderBarSpan?` / `orderBarLast?`）。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Base
open Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics
open Chan.Proofs.DirectionReadersStructure Chan.Proofs.SignalBasics
open ChanLab.Base ChanLab.Tower

universe u

@[expose] public section

/-- 两个分解满足严格保序嵌入 `f` 下的结构同构关系：层深、切点、观察起点、收笔方向逐位相同，
段表经 `Seg.mapEmb f` 映射，中枢表与完成块中枢经 `centerMapEmb f` 映射。 -/
structure IsEmbDecomp {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (d : Decomposition P) (d' : Decomposition Q) : Prop where
  depthEq : d'.depth = d.depth
  stepsEq : d'.steps = d.steps.map (Seg.mapEmb f)
  marksEq : d'.marks = d.marks
  originEq : d'.origin = d.origin
  centersEq : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f)
  completedEq : d'.ledger.completed.map (fun b => (b.first, b.stop, b.centers)) =
    d.ledger.completed.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f)))
  closingEq : ∀ i, d'.closingDir? i = d.closingDir? i

/-- K5 落单原始 K 线跨度：在切点 `cut > 0` 处触发信号时，对应的触发段 `cut - 1` 所覆盖的原始 K 线区间。 -/
def orderBarSpan? {P : Type u} [LinearOrder P] (d : Decomposition P) (cut : Nat) : Option Span :=
  if cut = 0 then none else (d.steps[cut - 1]?).map Seg.source

/-- K5 落单原始 K 线下标：在切点 `cut > 0` 处触发信号时，触发段所落定的最后一根原始 K 线下标。 -/
def orderBarLast? {P : Type u} [LinearOrder P] (d : Decomposition P) (cut : Nat) : Option Nat :=
  (orderBarSpan? d cut).map Span.last

end

public section

/-! ## 一、对偶行不变性与辅助引理 -/

private def orderEmbId (A : Type u) [LinearOrder A] : OrderEmb A A :=
  ⟨id, fun _ _ => Iff.rfl⟩

private theorem emb_inj' {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) : Function.Injective f.apply := by
  intro a b h
  exact le_antisymm ((f.le_iff a b).mp (le_of_eq h)) ((f.le_iff b a).mp (le_of_eq h.symm))

private theorem mapBarEmb_inj {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) : Function.Injective (mapBarEmb f) := by
  intro a b h
  cases a; cases b
  simp only [mapBarEmb, Bar.mk.injEq] at h
  have h1 := emb_inj' f h.1
  have h2 := emb_inj' f h.2
  subst h1; subst h2; rfl

private theorem segMapEmb_inj {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) : Function.Injective (Seg.mapEmb f) := by
  intro a b h
  cases a; cases b
  simp only [Seg.mapEmb, Seg.mk.injEq] at h
  rcases h with ⟨hd, hr, hs, hen, hex⟩
  have hr' := mapBarEmb_inj f hr
  have hen' := emb_inj' f hen
  have hex' := emb_inj' f hex
  subst hd; subst hr'; subst hs; subst hen'; subst hex'; rfl

private theorem hlaws_rank_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (f : OrderEmb A B)
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    r.rank k (xs.map (Seg.mapEmb f)) past i j = r.rank k xs past i j := by
  have h := hlaws k xs xs f past i j
  unfold checkStageInterfaceLaws at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2.1

private theorem hlaws_rank_dual {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    r.rank k (xs.map dualSeg) past i j = r.rank k xs past i j := by
  have h := hlaws k xs xs (orderEmbId A) past i j
  unfold checkStageInterfaceLaws at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.1

private theorem hlaws_confirmed_dual {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    r.confirmed k (xs.map dualSeg) past i j = r.confirmed k xs past i j := by
  have h := hlaws k xs xs (orderEmbId A) past i j
  unfold checkStageInterfaceLaws at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.2

/-- 序对偶下 `walkRow` 不变（接口律版）。 -/
theorem walkRow_dual {A : Type u} [LinearOrder A] {r : BlockRule.{u}}
    (hlaws : InterfaceLaws r) (k : Nat) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    walkRow r k (xs.map dualSeg) past i = walkRow r k xs past i :=
  walkRow_map_invariant dualSeg k xs (hlaws_rank_dual hlaws k xs) past i

/-- 序对偶下 `confirmedRow` 不变（接口律版）。 -/
theorem confirmedRow_dual {A : Type u} [LinearOrder A] {r : BlockRule.{u}}
    (hlaws : InterfaceLaws r) (k : Nat) (xs : List (Seg A)) :
    confirmedRow r k (xs.map dualSeg) = confirmedRow r k xs :=
  confirmedWalk_map_invariant dualSeg k xs (hlaws_rank_dual hlaws k xs)
    (hlaws_confirmed_dual hlaws k xs) [] 0

/-! ## 二、中枢构造与单层认证器的保序与对偶等变性 -/

private theorem canSeedCenter_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (xs : List (Seg P)) (i : Nat) :
    CanSeedCenter (xs.map (Seg.mapEmb f)) i = CanSeedCenter xs i := by
  unfold CanSeedCenter
  simp only [List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some a =>
    cases xs[i + 1]? with
    | none => rfl
    | some b =>
      cases xs[i + 2]? with
      | none => rfl
      | some c =>
        simp only [Option.map_some, mapSeg_seedBounds]
        exact decide_eq_decide.mpr (f.le_iff _ _)

private theorem canSeedCenter_dual {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) (i : Nat) :
    CanSeedCenter (xs.map dualSeg) i = CanSeedCenter xs i := by
  unfold CanSeedCenter
  simp only [List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some a =>
    cases xs[i + 1]? with
    | none => rfl
    | some b =>
      cases xs[i + 2]? with
      | none => rfl
      | some c =>
        simp only [Option.map_some, dualSeg_seedBounds]
        exact decide_eq_decide.mpr OrderDual.toDual_le_toDual

private theorem firstSeedIn_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (xs : List (Seg P)) (pos hi : Nat) :
    firstSeedIn (xs.map (Seg.mapEmb f)) pos hi = firstSeedIn xs pos hi := by
  unfold firstSeedIn
  by_cases h : pos + 3 ≤ hi
  · simp only [h, ↓reduceIte]
    congr 1; funext s; exact canSeedCenter_mapEmb f xs s
  · simp only [h, ↓reduceIte]

private theorem firstSeedIn_dual {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) (pos hi : Nat) :
    firstSeedIn (xs.map dualSeg) pos hi = firstSeedIn xs pos hi := by
  unfold firstSeedIn
  by_cases h : pos + 3 ≤ hi
  · simp only [h, ↓reduceIte]
    congr 1; funext s; exact canSeedCenter_dual xs s
  · simp only [h, ↓reduceIte]

private theorem centerStop_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (pol : CenterPolicy) (f : OrderEmb P Q) (xs : List (Seg P)) (s hi : Nat) :
    centerStop pol (xs.map (Seg.mapEmb f)) s hi = centerStop pol xs s hi := by
  cases pol with
  | maxExt => simp only [centerStop, extRun_mapEmb]
  | minSeed => rfl

private theorem centerStop_dual {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) (xs : List (Seg P)) (s hi : Nat) :
    centerStop pol (xs.map dualSeg) s hi = centerStop pol xs s hi := by
  cases pol with
  | maxExt => simp only [centerStop, extRun_dual]
  | minSeed => rfl

/-- 贪心中枢列在严格保序嵌入下逐枢映射。 -/
theorem greedyCenters_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (pol : CenterPolicy) (f : OrderEmb P Q) (xs : List (Seg P)) (pos hi : Nat) :
    greedyCenters pol (xs.map (Seg.mapEmb f)) pos hi =
      (greedyCenters pol xs pos hi).map (centerMapEmb f) := by
  rw [greedyCenters]
  conv_rhs => rw [greedyCenters]
  split
  · rename_i h1
    split
    · rfl
    · rename_i s h2
      have := (firstSeedIn_mapEmb f xs pos hi).symm.trans h1
      rw [h2] at this; cases this
  · rename_i s1 h1
    split
    · rename_i h2
      have := (firstSeedIn_mapEmb f xs pos hi).symm.trans h1
      rw [h2] at this; cases this
    · rename_i s2 h2
      have hs : some s1 = some s2 := h1.symm.trans ((firstSeedIn_mapEmb f xs pos hi).trans h2)
      cases hs
      have hpos_lt : pos < hi := by
        unfold firstSeedIn at h2
        split at h2
        · omega
        · cases h2
      simp only [centerStop_mapEmb pol f, window?_mapEmb f]
      cases hw : Center.window? xs s1 (centerStop pol xs s1 hi) with
      | none => rfl
      | some z =>
        simp only [Option.map_some]
        by_cases hlt : pos < centerStop pol xs s1 hi
        · simp only [hlt, ↓reduceDIte, List.map_cons]
          exact congrArg (centerMapEmb f z :: ·) (greedyCenters_mapEmb pol f xs (centerStop pol xs s1 hi) hi)
        · simp only [hlt, ↓reduceDIte, List.map_nil]
termination_by hi - pos
decreasing_by omega

/-- 贪心中枢列在序对偶下逐枢对偶。 -/
theorem greedyCenters_dual {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) (xs : List (Seg P)) (pos hi : Nat) :
    greedyCenters pol (xs.map dualSeg) pos hi =
      (greedyCenters pol xs pos hi).map Center.dual := by
  rw [greedyCenters]
  conv_rhs => rw [greedyCenters]
  split
  · rename_i h1
    split
    · rfl
    · rename_i s h2
      have := (firstSeedIn_dual xs pos hi).symm.trans h1
      rw [h2] at this; cases this
  · rename_i s1 h1
    split
    · rename_i h2
      have := (firstSeedIn_dual xs pos hi).symm.trans h1
      rw [h2] at this; cases this
    · rename_i s2 h2
      have hs : some s1 = some s2 := h1.symm.trans ((firstSeedIn_dual xs pos hi).trans h2)
      cases hs
      have hpos_lt : pos < hi := by
        unfold firstSeedIn at h2
        split at h2
        · omega
        · cases h2
      simp only [centerStop_dual pol, window?_dual]
      cases hw : Center.window? xs s1 (centerStop pol xs s1 hi) with
      | none => rfl
      | some z =>
        simp only [Option.map_some]
        by_cases hlt : pos < centerStop pol xs s1 hi
        · simp only [hlt, ↓reduceDIte, List.map_cons]
          exact congrArg (Center.dual z :: ·) (greedyCenters_dual pol xs (centerStop pol xs s1 hi) hi)
        · simp only [hlt, ↓reduceDIte, List.map_nil]
termination_by hi - pos
decreasing_by omega

private theorem mkFinishedList_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (pol : CenterPolicy) (f : OrderEmb P Q) (xs : List (Seg P)) (pairs : List (Nat × Nat))
    (hp : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ xs.length)
    (hp' : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ (xs.map (Seg.mapEmb f)).length) :
    (mkFinishedList pol (xs.map (Seg.mapEmb f)) pairs hp').map (fun b => (b.first, b.stop, b.centers)) =
      (mkFinishedList pol xs pairs hp).map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f))) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [mkFinishedList, List.map_cons, mkFinished, greedyCenters_mapEmb pol f]
    exact congrArg (_ :: ·) (ih _ _)

private theorem mkFinishedList_dual {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) (xs : List (Seg P)) (pairs : List (Nat × Nat))
    (hp : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ xs.length)
    (hp' : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ (xs.map dualSeg).length) :
    (mkFinishedList pol (xs.map dualSeg) pairs hp').map (fun b => (b.first, b.stop, b.centers)) =
      (mkFinishedList pol xs pairs hp).map (fun b => (b.first, b.stop, b.centers.map Center.dual)) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [mkFinishedList, List.map_cons, mkFinished, greedyCenters_dual pol]
    exact congrArg (_ :: ·) (ih _ _)

private theorem flatMap_map_of_list {α β γ δ : Type _} (ϕ : γ → δ)
    (c1 : α → List δ) (c2 : β → List γ) :
    ∀ (l1 : List α) (l2 : List β),
      l1.map c1 = l2.map (fun b => (c2 b).map ϕ) →
      l1.flatMap c1 = (l2.flatMap c2).map ϕ
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons, List.map_append, h.1, flatMap_map_of_list ϕ c1 c2 as bs h.2]

private theorem certifyStage_mapEmb_rel {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (f : OrderEmb P Q) (depth origin : Nat) (xs : List (Seg P)) (marks : List Nat) :
    match certifyStage pol r depth origin xs marks,
          certifyStage pol r depth origin (xs.map (Seg.mapEmb f)) marks with
    | none, none => True
    | some L, some L' =>
        L'.origin = L.origin ∧
        L'.centers = L.centers.map (centerMapEmb f) ∧
        L'.completed.map (fun b => (b.first, b.stop, b.centers)) =
          L.completed.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f)))
    | _, _ => False := by
  unfold certifyStage
  have hlen : (xs.map (Seg.mapEmb f)).length = xs.length := List.length_map _
  have hleg_iff :
      (∀ p ∈ (marks.zip marks.tail).zipIdx,
        (r.rank depth (xs.map (Seg.mapEmb f)) (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) ↔
      (∀ p ∈ (marks.zip marks.tail).zipIdx,
        (r.rank depth xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) := by
    simp only [hlaws_rank_mapEmb hlaws f]
  by_cases hOrg : origin ≤ xs.length
  · have hOrg' : origin ≤ (xs.map (Seg.mapEmb f)).length := by simpa [hlen] using hOrg
    rw [dite_eq_left hOrg, dite_eq_left hOrg']
    by_cases hValid : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ xs.length)
    · have hValid' : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ (xs.map (Seg.mapEmb f)).length) := by
        simpa [hlen] using hValid
      rw [dite_eq_left hValid, dite_eq_left hValid']
      by_cases hLeg : ∀ p ∈ (marks.zip marks.tail).zipIdx,
          (r.rank depth xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true
      · have hLeg' := hleg_iff.mpr hLeg
        rw [dite_eq_left hLeg, dite_eq_left hLeg']
        dsimp only
        refine ⟨rfl, ?_, ?_⟩
        · rw [List.map_append, hlen, greedyCenters_mapEmb pol f]
          congr 1
          have hm := mkFinishedList_mapEmb pol f xs (marks.zip marks.tail)
            (zip_tail_bounds hValid.2.1 hValid.2.2) (zip_tail_bounds hValid'.2.1 hValid'.2.2)
          have hproj : (mkFinishedList pol (xs.map (Seg.mapEmb f)) (marks.zip marks.tail)
              (zip_tail_bounds hValid'.2.1 hValid'.2.2)).map Finished.centers =
              (mkFinishedList pol xs (marks.zip marks.tail)
                (zip_tail_bounds hValid.2.1 hValid.2.2)).map (fun b => b.centers.map (centerMapEmb f)) := by
            have h1 := congrArg (List.map (fun t => t.2.2)) hm
            simp only [List.map_map] at h1
            exact h1
          exact flatMap_map_of_list (centerMapEmb f) Finished.centers Finished.centers _ _ hproj
        · exact mkFinishedList_mapEmb pol f xs (marks.zip marks.tail) _ _
      · have hLeg' : ¬ (∀ p ∈ (marks.zip marks.tail).zipIdx,
            (r.rank depth (xs.map (Seg.mapEmb f)) (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) :=
          fun h => hLeg (hleg_iff.mp h)
        rw [dite_eq_right hLeg, dite_eq_right hLeg']; trivial
    · have hValid' : ¬ (marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ (xs.map (Seg.mapEmb f)).length)) := by
        simpa [hlen] using hValid
      rw [dite_eq_right hValid, dite_eq_right hValid']; trivial
  · have hOrg' : ¬ (origin ≤ (xs.map (Seg.mapEmb f)).length) := by simpa [hlen] using hOrg
    rw [dite_eq_right hOrg, dite_eq_right hOrg']; trivial

private theorem certifyStage_dual_rel {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (depth origin : Nat) (xs : List (Seg P)) (marks : List Nat) :
    match certifyStage pol r depth origin xs marks,
          certifyStage pol r depth origin (xs.map dualSeg) marks with
    | none, none => True
    | some L, some L' =>
        L'.origin = L.origin ∧
        L'.centers = L.centers.map Center.dual ∧
        L'.completed.map (fun b => (b.first, b.stop, b.centers)) =
          L.completed.map (fun b => (b.first, b.stop, b.centers.map Center.dual))
    | _, _ => False := by
  unfold certifyStage
  have hlen : (xs.map dualSeg).length = xs.length := List.length_map _
  have hleg_iff :
      (∀ p ∈ (marks.zip marks.tail).zipIdx,
        (r.rank depth (xs.map dualSeg) (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) ↔
      (∀ p ∈ (marks.zip marks.tail).zipIdx,
        (r.rank depth xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) := by
    simp only [hlaws_rank_dual hlaws]
  by_cases hOrg : origin ≤ xs.length
  · have hOrg' : origin ≤ (xs.map dualSeg).length := by simpa [hlen] using hOrg
    rw [dite_eq_left hOrg, dite_eq_left hOrg']
    by_cases hValid : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ xs.length)
    · have hValid' : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ (xs.map dualSeg).length) := by
        simpa [hlen] using hValid
      rw [dite_eq_left hValid, dite_eq_left hValid']
      by_cases hLeg : ∀ p ∈ (marks.zip marks.tail).zipIdx,
          (r.rank depth xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true
      · have hLeg' := hleg_iff.mpr hLeg
        rw [dite_eq_left hLeg, dite_eq_left hLeg']
        dsimp only
        refine ⟨rfl, ?_, ?_⟩
        · rw [List.map_append, hlen, greedyCenters_dual pol]
          congr 1
          have hm := mkFinishedList_dual pol xs (marks.zip marks.tail)
            (zip_tail_bounds hValid.2.1 hValid.2.2) (zip_tail_bounds hValid'.2.1 hValid'.2.2)
          have hproj : (mkFinishedList pol (xs.map dualSeg) (marks.zip marks.tail)
              (zip_tail_bounds hValid'.2.1 hValid'.2.2)).map Finished.centers =
              (mkFinishedList pol xs (marks.zip marks.tail)
                (zip_tail_bounds hValid.2.1 hValid.2.2)).map (fun b => b.centers.map Center.dual) := by
            have h1 := congrArg (List.map (fun t => t.2.2)) hm
            simp only [List.map_map] at h1
            exact h1
          exact flatMap_map_of_list Center.dual Finished.centers Finished.centers _ _ hproj
        · exact mkFinishedList_dual pol xs (marks.zip marks.tail) _ _
      · have hLeg' : ¬ (∀ p ∈ (marks.zip marks.tail).zipIdx,
            (r.rank depth (xs.map dualSeg) (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) :=
          fun h => hLeg (hleg_iff.mp h)
        rw [dite_eq_right hLeg, dite_eq_right hLeg']; trivial
    · have hValid' : ¬ (marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ (xs.map dualSeg).length)) := by
        simpa [hlen] using hValid
      rw [dite_eq_right hValid, dite_eq_right hValid']; trivial
  · have hOrg' : ¬ (origin ≤ (xs.map dualSeg).length) := by simpa [hlen] using hOrg
    rw [dite_eq_right hOrg, dite_eq_right hOrg']; trivial

/-- 深度 0 分解在严格保序嵌入下产生 `IsEmbDecomp f` 成对分解。 -/
theorem decompAtDepth0?_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (f : OrderEmb P Q) (origin : Nat) (xs : List (Seg P)) :
    match decompAtDepth0? pol r origin xs,
          decompAtDepth0? pol r origin (xs.map (Seg.mapEmb f)) with
    | none, none => True
    | some d, some d' => IsEmbDecomp f d d'
    | _, _ => False := by
  unfold decompAtDepth0?
  dsimp only
  rw [walkRow_mapEmb hlaws 0 f xs [] 0]
  have hrel := certifyStage_mapEmb_rel pol hlaws f 0 origin xs (0 :: walkRow r 0 xs [] 0)
  cases h1 : certifyStage pol r 0 origin xs (0 :: walkRow r 0 xs [] 0) with
  | none =>
    cases h2 : certifyStage pol r 0 origin (xs.map (Seg.mapEmb f)) (0 :: walkRow r 0 xs [] 0) with
    | none => trivial
    | some _ => rw [h1, h2] at hrel; cases hrel
  | some L =>
    cases h2 : certifyStage pol r 0 origin (xs.map (Seg.mapEmb f)) (0 :: walkRow r 0 xs [] 0) with
    | none => rw [h1, h2] at hrel; cases hrel
    | some L' =>
      rw [h1, h2] at hrel
      dsimp only at hrel ⊢
      refine ⟨rfl, rfl, rfl, hrel.1, hrel.2.1, hrel.2.2, ?_⟩
      intro i
      simp only [List.getElem?_map, Option.map_map]
      cases xs[i]? <;> rfl

/-- 深度 0 分解在序对偶下产生主线 `IsDualDecomp` 成对分解。 -/
theorem decompAtDepth0?_dual {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (origin : Nat) (xs : List (Seg P)) :
    match decompAtDepth0? pol r origin xs,
          decompAtDepth0? pol r origin (xs.map dualSeg) with
    | none, none => True
    | some d, some d' => IsDualDecomp d d'
    | _, _ => False := by
  unfold decompAtDepth0?
  dsimp only
  rw [walkRow_dual hlaws 0 xs [] 0]
  have hrel := certifyStage_dual_rel pol hlaws 0 origin xs (0 :: walkRow r 0 xs [] 0)
  cases h1 : certifyStage pol r 0 origin xs (0 :: walkRow r 0 xs [] 0) with
  | none =>
    cases h2 : certifyStage pol r 0 origin (xs.map dualSeg) (0 :: walkRow r 0 xs [] 0) with
    | none => trivial
    | some _ => rw [h1, h2] at hrel; cases hrel
  | some L =>
    cases h2 : certifyStage pol r 0 origin (xs.map dualSeg) (0 :: walkRow r 0 xs [] 0) with
    | none => rw [h1, h2] at hrel; cases hrel
    | some L' =>
      rw [h1, h2] at hrel
      dsimp only at hrel ⊢
      refine ⟨rfl, rfl, rfl, hrel.1, hrel.2.1, hrel.2.2, ?_⟩
      intro i
      simp only [List.getElem?_map, Option.map_map]
      cases xs[i]? <;> rfl

private theorem realize_mapStageEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (dir : CoarseDirPolicy) (f : OrderEmb A B) (s : Stage A) (cuts : List (List Nat)) :
    realize dir (mapStageEmb f s) cuts =
      (realize dir s cuts).map (fun p => (p.1.map (fun q => (mapStageEmb f q.1, q.2)), mapStageEmb f p.2)) := by
  induction cuts generalizing s with
  | nil => rfl
  | cons row rows ih =>
    unfold realize
    rw [ascend_mapStageEmb f s dir row]
    cases s.ascend dir row with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih q.2]
      cases realize dir q.2 rows with
      | none => rfl
      | some qq => rfl

private theorem realize_dualStage {A : Type u} [LinearOrder A]
    (dir : CoarseDirPolicy) (s : Stage A) (cuts : List (List Nat)) :
    realize dir (dualStage s) cuts =
      (realize dir s cuts).map (fun p => (p.1.map (fun q => (dualStage q.1, q.2)), dualStage p.2)) := by
  induction cuts generalizing s with
  | nil => rfl
  | cons row rows ih =>
    unfold realize
    rw [ascend_dualStage s dir row]
    cases s.ascend dir row with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih q.2]
      cases realize dir q.2 rows with
      | none => rfl
      | some qq => rfl

private theorem closingDirBefore?_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (base : AltSeq P) (stop : Nat) :
    closingDirBefore? (base.mapEmb f) stop = closingDirBefore? base stop := by
  unfold closingDirBefore? AltSeq.mapEmb
  cases stop with
  | zero => rfl
  | succ k =>
    simp only [List.getElem?_map, Option.map_map]
    cases base.items[k]? <;> rfl

private theorem closingDirBefore?_dual {P : Type u} [LinearOrder P]
    (base : AltSeq P) (stop : Nat) :
    closingDirBefore? (dualAltSeq base) stop = (closingDirBefore? base stop).map Dir.flip := by
  unfold closingDirBefore? dualAltSeq
  cases stop with
  | zero => rfl
  | succ k =>
    simp only [List.getElem?_map, Option.map_map]
    cases base.items[k]? <;> rfl

private theorem ofTowerStage?_eq_none_of_stages_none {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (depth : Nat)
    (cert : (xs : List (Seg P)) → (marks : List Nat) → Option (StageLedger r depth xs marks))
    (hs : t.stages? = none) :
    Decomposition.ofTowerStage? t depth cert = none := by
  unfold Decomposition.ofTowerStage?
  split
  · rfl
  · rename_i hs'; rw [hs] at hs'; cases hs'

private theorem ofTowerStage?_eq_none_of_pick_none {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (depth : Nat)
    (cert : (xs : List (Seg P)) → (marks : List Nat) → Option (StageLedger r depth xs marks))
    {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top))
    (hp : (if depth == levels.length then some (top, [0]) else levels[depth]?) = none) :
    Decomposition.ofTowerStage? t depth cert = none := by
  unfold Decomposition.ofTowerStage?
  split
  · rfl
  · rename_i levels' top' hs'
    rw [hs] at hs'; simp only [Option.some.injEq, Prod.mk.injEq] at hs'
    rcases hs' with ⟨rfl, rfl⟩
    split
    · rfl
    · rename_i stage marks hp'; rw [hp] at hp'; cases hp'

private theorem ofTowerStage?_eq_of_pick_some {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (depth : Nat)
    (cert : (xs : List (Seg P)) → (marks : List Nat) → Option (StageLedger r depth xs marks))
    {levels : List (Stage P × List Nat)} {top : Stage P} {stage : Stage P} {marks : List Nat}
    (hs : t.stages? = some (levels, top))
    (hp : (if depth == levels.length then some (top, [0]) else levels[depth]?) = some (stage, marks)) :
    (cert stage.items marks = none ∧ Decomposition.ofTowerStage? t depth cert = none) ∨
    ∃ (L : StageLedger r depth stage.items marks) (d : Decomposition P),
      cert stage.items marks = some L ∧
      Decomposition.ofTowerStage? t depth cert = some d ∧
      d.depth = depth ∧ d.steps = stage.items ∧ d.marks = marks ∧
      d.origin = L.origin ∧ d.ledger.centers = L.centers ∧
      d.ledger.completed.map (fun b => (b.first, b.stop, b.centers)) =
        L.completed.map (fun b => (b.first, b.stop, b.centers)) ∧
      d.closingDir? = t.closingDir? depth := by
  unfold Decomposition.ofTowerStage?
  split
  · rename_i hs'; rw [hs] at hs'; cases hs'
  · rename_i levels' top' hs'
    rw [hs] at hs'; simp only [Option.some.injEq, Prod.mk.injEq] at hs'
    rcases hs' with ⟨rfl, rfl⟩
    split
    · rename_i hp'; rw [hp] at hp'; cases hp'
    · rename_i stage' marks' hp'
      rw [hp] at hp'; simp only [Option.some.injEq, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl⟩
      cases hc : cert stage.items marks with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some L => exact Or.inr ⟨L, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ofTowerStage?_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (f : OrderEmb P Q) (depth origin : Nat) (base : AltSeq P)
    (t : LevelTower r dir base) (t' : LevelTower r dir (base.mapEmb f))
    (hcuts : t'.cuts = t.cuts) :
    match Decomposition.ofTowerStage? t depth (certifyStage pol r depth origin),
          Decomposition.ofTowerStage? t' depth (certifyStage pol r depth origin) with
    | none, none => True
    | some d, some d' => IsEmbDecomp f d d'
    | _, _ => False := by
  have hstage0 : Stage.bottom (base.mapEmb f) = mapStageEmb f (Stage.bottom base) := by
    simp [Stage.bottom, AltSeq.mapEmb, mapStageEmb]
  have hreal_eq : t'.stages? =
      t.stages?.map (fun p => (p.1.map (fun q => (mapStageEmb f q.1, q.2)), mapStageEmb f p.2)) := by
    unfold LevelTower.stages?
    rw [hstage0, hcuts]; exact realize_mapStageEmb dir f (Stage.bottom base) t.cuts
  cases hs1 : t.stages? with
  | none =>
    have hs2 : t'.stages? = none := by rw [hreal_eq, hs1]; rfl
    rw [ofTowerStage?_eq_none_of_stages_none t depth _ hs1,
      ofTowerStage?_eq_none_of_stages_none t' depth _ hs2]
    trivial
  | some p =>
    rcases p with ⟨levels, top⟩
    have hs2 : t'.stages? = some (levels.map (fun q => (mapStageEmb f q.1, q.2)), mapStageEmb f top) := by
      rw [hreal_eq, hs1]; rfl
    have hst_eq :
        (if depth == (levels.map (fun q => (mapStageEmb f q.1, q.2))).length
         then some (mapStageEmb f top, [0])
         else (levels.map (fun q => (mapStageEmb f q.1, q.2)))[depth]?) =
        (if depth == levels.length then some (top, [0]) else levels[depth]?).map
          (fun q => (mapStageEmb f q.1, q.2)) := by
      simp only [List.length_map]
      by_cases hd : (depth == levels.length) = true
      · simp [hd]
      · simp [hd, List.getElem?_map]
    cases hp1 : (if depth == levels.length then some (top, [0]) else levels[depth]?) with
    | none =>
      have hp2 : (if depth == (levels.map (fun q => (mapStageEmb f q.1, q.2))).length
          then some (mapStageEmb f top, [0])
          else (levels.map (fun q => (mapStageEmb f q.1, q.2)))[depth]?) = none := by
        rw [hst_eq, hp1]; rfl
      rw [ofTowerStage?_eq_none_of_pick_none t depth _ hs1 hp1,
        ofTowerStage?_eq_none_of_pick_none t' depth _ hs2 hp2]
      trivial
    | some q =>
      rcases q with ⟨stage, marks⟩
      have hp2 : (if depth == (levels.map (fun q => (mapStageEmb f q.1, q.2))).length
          then some (mapStageEmb f top, [0])
          else (levels.map (fun q => (mapStageEmb f q.1, q.2)))[depth]?) =
          some (mapStageEmb f stage, marks) := by
        rw [hst_eq, hp1]; rfl
      have hcert1 := ofTowerStage?_eq_of_pick_some t depth (certifyStage pol r depth origin) hs1 hp1
      have hcert2 := ofTowerStage?_eq_of_pick_some t' depth (certifyStage pol r depth origin) hs2 hp2
      have hrel := certifyStage_mapEmb_rel pol hlaws f depth origin stage.items marks
      dsimp only [mapStageEmb] at hcert2 hrel ⊢
      rcases hcert1 with ⟨hc1, hd1⟩ | ⟨L, d, hc1, hd1, hd_dep, hd_st, hd_mk, hd_org, hd_c, hd_comp, hd_cl⟩
      · rcases hcert2 with ⟨_, hd2⟩ | ⟨_, _, hc2, _⟩
        · rw [hd1, hd2]; trivial
        · rw [hc1, hc2] at hrel; cases hrel
      · rcases hcert2 with ⟨hc2, _⟩ | ⟨L', d', hc2, hd2, hd'_dep, hd'_st, hd'_mk, hd'_org, hd'_c, hd'_comp, hd'_cl⟩
        · rw [hc1, hc2] at hrel; cases hrel
        · rw [hc1, hc2] at hrel
          rw [hd1, hd2]
          dsimp only at hrel ⊢
          refine ⟨by rw [hd'_dep, hd_dep], by rw [hd'_st, hd_st], by rw [hd'_mk, hd_mk],
            by rw [hd'_org, hd_org, hrel.1], by rw [hd'_c, hd_c, hrel.2.1], ?_, ?_⟩
          · rw [hd'_comp, hrel.2.2]
            have h1 := congrArg (List.map (fun t => (t.1, t.2.1, t.2.2.map (centerMapEmb f)))) hd_comp
            simp only [List.map_map] at h1
            exact h1.symm
          · intro i
            rw [hd'_cl, hd_cl]
            unfold LevelTower.closingDir?
            cases depth with
            | zero =>
              dsimp only [AltSeq.mapEmb]
              simp only [List.getElem?_map, Option.map_map]
              cases base.items[i]? <;> rfl
            | succ n =>
              dsimp only [bind, Option.bind]
              rw [hcuts]
              cases t.cuts[n]? with
              | none => rfl
              | some row =>
                dsimp only
                cases row[i + 1]? with
                | none => rfl
                | some stop => exact closingDirBefore?_mapEmb f base stop

private theorem ofTowerStage?_dual {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat) (base : AltSeq P)
    (t : LevelTower r dir base) (t' : LevelTower r dir (dualAltSeq base))
    (hcuts : t'.cuts = t.cuts) :
    match Decomposition.ofTowerStage? t depth (certifyStage pol r depth origin),
          Decomposition.ofTowerStage? t' depth (certifyStage pol r depth origin) with
    | none, none => True
    | some d, some d' => IsDualDecomp d d'
    | _, _ => False := by
  have hstage0 : Stage.bottom (dualAltSeq base) = dualStage (Stage.bottom base) := by
    simp [Stage.bottom, dualAltSeq, dualStage]
  have hreal_eq : t'.stages? =
      t.stages?.map (fun p => (p.1.map (fun q => (dualStage q.1, q.2)), dualStage p.2)) := by
    unfold LevelTower.stages?
    rw [hstage0, hcuts]; exact realize_dualStage dir (Stage.bottom base) t.cuts
  cases hs1 : t.stages? with
  | none =>
    have hs2 : t'.stages? = none := by rw [hreal_eq, hs1]; rfl
    rw [ofTowerStage?_eq_none_of_stages_none t depth _ hs1,
      ofTowerStage?_eq_none_of_stages_none t' depth _ hs2]
    trivial
  | some p =>
    rcases p with ⟨levels, top⟩
    have hs2 : t'.stages? = some (levels.map (fun q => (dualStage q.1, q.2)), dualStage top) := by
      rw [hreal_eq, hs1]; rfl
    have hst_eq :
        (if depth == (levels.map (fun q => (dualStage q.1, q.2))).length
         then some (dualStage top, [0])
         else (levels.map (fun q => (dualStage q.1, q.2)))[depth]?) =
        (if depth == levels.length then some (top, [0]) else levels[depth]?).map
          (fun q => (dualStage q.1, q.2)) := by
      simp only [List.length_map]
      by_cases hd : (depth == levels.length) = true
      · simp [hd]
      · simp [hd, List.getElem?_map]
    cases hp1 : (if depth == levels.length then some (top, [0]) else levels[depth]?) with
    | none =>
      have hp2 : (if depth == (levels.map (fun q => (dualStage q.1, q.2))).length
          then some (dualStage top, [0])
          else (levels.map (fun q => (dualStage q.1, q.2)))[depth]?) = none := by
        rw [hst_eq, hp1]; rfl
      rw [ofTowerStage?_eq_none_of_pick_none t depth _ hs1 hp1,
        ofTowerStage?_eq_none_of_pick_none t' depth _ hs2 hp2]
      trivial
    | some q =>
      rcases q with ⟨stage, marks⟩
      have hp2 : (if depth == (levels.map (fun q => (dualStage q.1, q.2))).length
          then some (dualStage top, [0])
          else (levels.map (fun q => (dualStage q.1, q.2)))[depth]?) =
          some (dualStage stage, marks) := by
        rw [hst_eq, hp1]; rfl
      have hcert1 := ofTowerStage?_eq_of_pick_some t depth (certifyStage pol r depth origin) hs1 hp1
      have hcert2 := ofTowerStage?_eq_of_pick_some t' depth (certifyStage pol r depth origin) hs2 hp2
      have hrel := certifyStage_dual_rel pol hlaws depth origin stage.items marks
      dsimp only [dualStage] at hcert2 hrel ⊢
      rcases hcert1 with ⟨hc1, hd1⟩ | ⟨L, d, hc1, hd1, hd_dep, hd_st, hd_mk, hd_org, hd_c, hd_comp, hd_cl⟩
      · rcases hcert2 with ⟨_, hd2⟩ | ⟨_, _, hc2, _⟩
        · rw [hd1, hd2]; trivial
        · rw [hc1, hc2] at hrel; cases hrel
      · rcases hcert2 with ⟨hc2, _⟩ | ⟨L', d', hc2, hd2, hd'_dep, hd'_st, hd'_mk, hd'_org, hd'_c, hd'_comp, hd'_cl⟩
        · rw [hc1, hc2] at hrel; cases hrel
        · rw [hc1, hc2] at hrel
          rw [hd1, hd2]
          dsimp only at hrel ⊢
          refine ⟨by rw [hd'_dep, hd_dep], by rw [hd'_st, hd_st], by rw [hd'_mk, hd_mk],
            by rw [hd'_org, hd_org, hrel.1], by rw [hd'_c, hd_c, hrel.2.1], ?_, ?_⟩
          · rw [hd'_comp, hrel.2.2]
            have h1 := congrArg (List.map (fun t => (t.1, t.2.1, t.2.2.map Center.dual))) hd_comp
            simp only [List.map_map] at h1
            exact h1.symm
          · intro i
            rw [hd'_cl, hd_cl]
            unfold LevelTower.closingDir?
            cases depth with
            | zero =>
              dsimp only [dualAltSeq]
              simp only [List.getElem?_map, Option.map_map]
              cases base.items[i]? <;> rfl
            | succ n =>
              dsimp only [bind, Option.bind]
              rw [hcuts]
              cases t.cuts[n]? with
              | none => rfl
              | some row =>
                dsimp only
                cases row[i + 1]? with
                | none => rfl
                | some stop => exact closingDirBefore?_dual base stop

private theorem mapM_mkCutChain?_cast {n m : Nat} (h : m = n) (rs : List (List Nat)) :
    rs.mapM (mkCutChain? m) =
      (rs.mapM (mkCutChain? n)).map (List.map fun c =>
        ⟨c.marks, c.nonempty, c.increasing, fun j hj => by rw [h]; exact c.bounded j hj⟩) := by
  subst h
  have hid : (fun c : CutChain m =>
      (⟨c.marks, c.nonempty, c.increasing, fun j hj => c.bounded j hj⟩ : CutChain m)) = id :=
    funext fun c => by cases c; rfl
  simp [hid]

private theorem canonicalTower?_mapEmb_rel {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (f : OrderEmb P Q) (base : AltSeq P) :
    match canonicalTower? r dir base, canonicalTower? r dir (base.mapEmb f) with
    | none, none => True
    | some t, some t' => t'.cuts = t.cuts
    | _, _ => False := by
  unfold canonicalTower?
  have hcuts : canonicalCuts r dir (base.mapEmb f) = canonicalCuts r dir base :=
    canonicalCuts_mapEmb hlaws dir f base
  have hlen : (base.mapEmb f).items.length = base.items.length := List.length_map _
  have hmapM : (canonicalCuts r dir (base.mapEmb f)).mapM (mkCutChain? (base.mapEmb f).items.length) =
      ((canonicalCuts r dir base).mapM (mkCutChain? base.items.length)).map
        (List.map fun c => ⟨c.marks, c.nonempty, c.increasing, fun j hj => by rw [hlen]; exact c.bounded j hj⟩) := by
    rw [hcuts]; exact mapM_mkCutChain?_cast hlen (canonicalCuts r dir base)
  dsimp only
  rw [hmapM]
  cases hm1 : (canonicalCuts r dir base).mapM (mkCutChain? base.items.length) with
  | none => trivial
  | some rows =>
    simp only [Option.map_some]
    set rows' : List (CutChain (base.mapEmb f).items.length) :=
      rows.map fun c => ⟨c.marks, c.nonempty, c.increasing, fun j hj => by rw [hlen]; exact c.bounded j hj⟩
    have hmarks_eq : rows'.map CutChain.marks = rows.map CutChain.marks := by
      dsimp only [rows']; rw [List.map_map]; rfl
    have hnest_iff :
        (∀ p ∈ rows'.zip rows'.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks) ↔
        (∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks) := by
      have hzip : (rows'.zip rows'.tail).map (fun p => (p.1.marks, p.2.marks)) =
          (rows.zip rows.tail).map (fun p => (p.1.marks, p.2.marks)) := by
        cases rows with
        | nil => rfl
        | cons a as =>
          simp only [rows', List.map_cons, List.tail_cons]
          have aux : ∀ (l1 l2 : List (CutChain base.items.length)),
              ((l1.map fun c => (⟨c.marks, c.nonempty, c.increasing, fun j hj => by rw [hlen]; exact c.bounded j hj⟩ :
                  CutChain (base.mapEmb f).items.length)).zip
               (l2.map fun c => (⟨c.marks, c.nonempty, c.increasing, fun j hj => by rw [hlen]; exact c.bounded j hj⟩ :
                  CutChain (base.mapEmb f).items.length))).map (fun p => (p.1.marks, p.2.marks)) =
              (l1.zip l2).map (fun p => (p.1.marks, p.2.marks)) := by
            intro l1; induction l1 with
            | nil => intro l2; rfl
            | cons x xs ih =>
              intro l2; cases l2 with
              | nil => rfl
              | cons y ys => simp only [List.map_cons, List.zip_cons_cons, ih ys]
          exact aux (a :: as) as
      constructor
      · intro h p hp j hj
        have hm : (p.1.marks, p.2.marks) ∈ (rows'.zip rows'.tail).map (fun q => (q.1.marks, q.2.marks)) := by
          rw [hzip]; exact List.mem_map_of_mem hp
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at hqeq
        rw [← hqeq.1]
        exact h q hq j (by rw [hqeq.2]; exact hj)
      · intro h p hp j hj
        have hm : (p.1.marks, p.2.marks) ∈ (rows.zip rows.tail).map (fun q => (q.1.marks, q.2.marks)) := by
          rw [← hzip]; exact List.mem_map_of_mem hp
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at hqeq
        rw [← hqeq.1]
        exact h q hq j (by rw [hqeq.2]; exact hj)
    have hanch_iff : (∀ row ∈ rows', row.anchoredZero) ↔ (∀ row ∈ rows, row.anchoredZero) := by
      simp only [rows', List.mem_map, CutChain.anchoredZero]
      constructor
      · intro h r hr; exact h _ ⟨r, hr, rfl⟩
      · intro h r ⟨r0, hr0, heq⟩; subst heq; exact h r0 hr0
    have hstage0 : Stage.bottom (base.mapEmb f) = mapStageEmb f (Stage.bottom base) := by
      simp [Stage.bottom, AltSeq.mapEmb, mapStageEmb]
    have hreal_iff :
        (realize dir (Stage.bottom (base.mapEmb f)) (rows'.map CutChain.marks)).isSome = true ↔
        (realize dir (Stage.bottom base) (rows.map CutChain.marks)).isSome = true := by
      rw [hstage0, hmarks_eq, realize_mapStageEmb]; simp
    by_cases hN : ∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks
    · have hN' : ∀ p ∈ rows'.zip rows'.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks := hnest_iff.mpr hN
      rw [dite_eq_left hN]
      have hsub : (if hNest : ∀ p ∈ rows'.zip rows'.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks then
          if hAnch : ∀ row ∈ rows', row.anchoredZero then
            if hReal : (realize dir (Stage.bottom (base.mapEmb f)) (rows'.map CutChain.marks)).isSome = true then
              some (⟨⟨rows', hNest⟩, hAnch, hReal⟩ : LevelTower r dir (base.mapEmb f))
            else none
          else none
        else none) =
          if hAnch : ∀ row ∈ rows', row.anchoredZero then
            if hReal : (realize dir (Stage.bottom (base.mapEmb f)) (rows'.map CutChain.marks)).isSome = true then
              some (⟨⟨rows', hN'⟩, hAnch, hReal⟩ : LevelTower r dir (base.mapEmb f))
            else none
          else none := dite_eq_left hN'
      rw [hsub]
      by_cases hA : ∀ row ∈ rows, row.anchoredZero
      · have hA' : ∀ row ∈ rows', row.anchoredZero := hanch_iff.mpr hA
        rw [dite_eq_left hA]
        have hsubA : (if hAnch : ∀ row ∈ rows', row.anchoredZero then
            if hReal : (realize dir (Stage.bottom (base.mapEmb f)) (rows'.map CutChain.marks)).isSome = true then
              some (⟨⟨rows', hN'⟩, hAnch, hReal⟩ : LevelTower r dir (base.mapEmb f))
            else none
          else none) =
            if hReal : (realize dir (Stage.bottom (base.mapEmb f)) (rows'.map CutChain.marks)).isSome = true then
              some (⟨⟨rows', hN'⟩, hA', hReal⟩ : LevelTower r dir (base.mapEmb f))
            else none := dite_eq_left hA'
        rw [hsubA]
        by_cases hR : (realize dir (Stage.bottom base) (rows.map CutChain.marks)).isSome = true
        · have hR' : (realize dir (Stage.bottom (base.mapEmb f)) (rows'.map CutChain.marks)).isSome = true :=
            hreal_iff.mpr hR
          rw [dite_eq_left hR, dite_eq_left hR']
          exact hmarks_eq
        · have hR' : ¬ ((realize dir (Stage.bottom (base.mapEmb f)) (rows'.map CutChain.marks)).isSome = true) :=
            fun h => hR (hreal_iff.mp h)
          rw [dite_eq_right hR, dite_eq_right hR']; trivial
      · have hA' : ¬ (∀ row ∈ rows', row.anchoredZero) := fun h => hA (hanch_iff.mp h)
        rw [dite_eq_right hA, dite_eq_right hA']; trivial
    · have hN' : ¬ (∀ p ∈ rows'.zip rows'.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks) :=
        fun h => hN (hnest_iff.mp h)
      rw [dite_eq_right hN, dite_eq_right hN']; trivial

private theorem canonicalTower?_dual_rel {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (base : AltSeq P) :
    match canonicalTower? r dir base, canonicalTower? r dir (dualAltSeq base) with
    | none, none => True
    | some t, some t' => t'.cuts = t.cuts
    | _, _ => False := by
  unfold canonicalTower?
  have hcuts : canonicalCuts r dir (dualAltSeq base) = canonicalCuts r dir base :=
    canonicalCuts_dual hlaws dir base
  have hlen : (dualAltSeq base).items.length = base.items.length := List.length_map _
  have hmapM : (canonicalCuts r dir (dualAltSeq base)).mapM (mkCutChain? (dualAltSeq base).items.length) =
      ((canonicalCuts r dir base).mapM (mkCutChain? base.items.length)).map
        (List.map fun c => ⟨c.marks, c.nonempty, c.increasing, fun j hj => by rw [hlen]; exact c.bounded j hj⟩) := by
    rw [hcuts]; exact mapM_mkCutChain?_cast hlen (canonicalCuts r dir base)
  dsimp only
  rw [hmapM]
  cases hm1 : (canonicalCuts r dir base).mapM (mkCutChain? base.items.length) with
  | none => trivial
  | some rows =>
    simp only [Option.map_some]
    set rows' : List (CutChain (dualAltSeq base).items.length) :=
      rows.map fun c => ⟨c.marks, c.nonempty, c.increasing, fun j hj => by rw [hlen]; exact c.bounded j hj⟩
    have hmarks_eq : rows'.map CutChain.marks = rows.map CutChain.marks := by
      dsimp only [rows']; rw [List.map_map]; rfl
    have hnest_iff :
        (∀ p ∈ rows'.zip rows'.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks) ↔
        (∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks) := by
      have hzip : (rows'.zip rows'.tail).map (fun p => (p.1.marks, p.2.marks)) =
          (rows.zip rows.tail).map (fun p => (p.1.marks, p.2.marks)) := by
        cases rows with
        | nil => rfl
        | cons a as =>
          simp only [rows', List.map_cons, List.tail_cons]
          have aux : ∀ (l1 l2 : List (CutChain base.items.length)),
              ((l1.map fun c => (⟨c.marks, c.nonempty, c.increasing, fun j hj => by rw [hlen]; exact c.bounded j hj⟩ :
                  CutChain (dualAltSeq base).items.length)).zip
               (l2.map fun c => (⟨c.marks, c.nonempty, c.increasing, fun j hj => by rw [hlen]; exact c.bounded j hj⟩ :
                  CutChain (dualAltSeq base).items.length))).map (fun p => (p.1.marks, p.2.marks)) =
              (l1.zip l2).map (fun p => (p.1.marks, p.2.marks)) := by
            intro l1; induction l1 with
            | nil => intro l2; rfl
            | cons x xs ih =>
              intro l2; cases l2 with
              | nil => rfl
              | cons y ys => simp only [List.map_cons, List.zip_cons_cons, ih ys]
          exact aux (a :: as) as
      constructor
      · intro h p hp j hj
        have hm : (p.1.marks, p.2.marks) ∈ (rows'.zip rows'.tail).map (fun q => (q.1.marks, q.2.marks)) := by
          rw [hzip]; exact List.mem_map_of_mem hp
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at hqeq
        rw [← hqeq.1]
        exact h q hq j (by rw [hqeq.2]; exact hj)
      · intro h p hp j hj
        have hm : (p.1.marks, p.2.marks) ∈ (rows.zip rows.tail).map (fun q => (q.1.marks, q.2.marks)) := by
          rw [← hzip]; exact List.mem_map_of_mem hp
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at hqeq
        rw [← hqeq.1]
        exact h q hq j (by rw [hqeq.2]; exact hj)
    have hanch_iff : (∀ row ∈ rows', row.anchoredZero) ↔ (∀ row ∈ rows, row.anchoredZero) := by
      simp only [rows', List.mem_map, CutChain.anchoredZero]
      constructor
      · intro h r hr; exact h _ ⟨r, hr, rfl⟩
      · intro h r ⟨r0, hr0, heq⟩; subst heq; exact h r0 hr0
    have hstage0 : Stage.bottom (dualAltSeq base) = dualStage (Stage.bottom base) := by
      simp [Stage.bottom, dualAltSeq, dualStage]
    have hreal_iff :
        (realize dir (Stage.bottom (dualAltSeq base)) (rows'.map CutChain.marks)).isSome = true ↔
        (realize dir (Stage.bottom base) (rows.map CutChain.marks)).isSome = true := by
      rw [hstage0, hmarks_eq, realize_dualStage]; simp
    by_cases hN : ∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks
    · have hN' : ∀ p ∈ rows'.zip rows'.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks := hnest_iff.mpr hN
      rw [dite_eq_left hN]
      have hsub : (if hNest : ∀ p ∈ rows'.zip rows'.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks then
          if hAnch : ∀ row ∈ rows', row.anchoredZero then
            if hReal : (realize dir (Stage.bottom (dualAltSeq base)) (rows'.map CutChain.marks)).isSome = true then
              some (⟨⟨rows', hNest⟩, hAnch, hReal⟩ : LevelTower r dir (dualAltSeq base))
            else none
          else none
        else none) =
          if hAnch : ∀ row ∈ rows', row.anchoredZero then
            if hReal : (realize dir (Stage.bottom (dualAltSeq base)) (rows'.map CutChain.marks)).isSome = true then
              some (⟨⟨rows', hN'⟩, hAnch, hReal⟩ : LevelTower r dir (dualAltSeq base))
            else none
          else none := dite_eq_left hN'
      rw [hsub]
      by_cases hA : ∀ row ∈ rows, row.anchoredZero
      · have hA' : ∀ row ∈ rows', row.anchoredZero := hanch_iff.mpr hA
        rw [dite_eq_left hA]
        have hsubA : (if hAnch : ∀ row ∈ rows', row.anchoredZero then
            if hReal : (realize dir (Stage.bottom (dualAltSeq base)) (rows'.map CutChain.marks)).isSome = true then
              some (⟨⟨rows', hN'⟩, hAnch, hReal⟩ : LevelTower r dir (dualAltSeq base))
            else none
          else none) =
            if hReal : (realize dir (Stage.bottom (dualAltSeq base)) (rows'.map CutChain.marks)).isSome = true then
              some (⟨⟨rows', hN'⟩, hA', hReal⟩ : LevelTower r dir (dualAltSeq base))
            else none := dite_eq_left hA'
        rw [hsubA]
        by_cases hR : (realize dir (Stage.bottom base) (rows.map CutChain.marks)).isSome = true
        · have hR' : (realize dir (Stage.bottom (dualAltSeq base)) (rows'.map CutChain.marks)).isSome = true :=
            hreal_iff.mpr hR
          rw [dite_eq_left hR, dite_eq_left hR']
          exact hmarks_eq
        · have hR' : ¬ ((realize dir (Stage.bottom (dualAltSeq base)) (rows'.map CutChain.marks)).isSome = true) :=
            fun h => hR (hreal_iff.mp h)
          rw [dite_eq_right hR, dite_eq_right hR']; trivial
      · have hA' : ¬ (∀ row ∈ rows', row.anchoredZero) := fun h => hA (hanch_iff.mp h)
        rw [dite_eq_right hA, dite_eq_right hA']; trivial
    · have hN' : ¬ (∀ p ∈ rows'.zip rows'.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks) :=
        fun h => hN (hnest_iff.mp h)
      rw [dite_eq_right hN, dite_eq_right hN']; trivial

/-- 任意深度规范塔分解在严格保序嵌入下产生 `IsEmbDecomp f` 成对分解。 -/
theorem decompAtDepth?_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (f : OrderEmb P Q) (depth origin : Nat) (base : AltSeq P) :
    match decompAtDepth? pol r dir depth origin base,
          decompAtDepth? pol r dir depth origin (base.mapEmb f) with
    | none, none => True
    | some d, some d' => IsEmbDecomp f d d'
    | _, _ => False := by
  unfold decompAtDepth?
  have ht := canonicalTower?_mapEmb_rel hlaws dir f base
  cases h1 : canonicalTower? r dir base with
  | none =>
    cases h2 : canonicalTower? r dir (base.mapEmb f) with
    | none => trivial
    | some _ => rw [h1, h2] at ht; cases ht
  | some t =>
    cases h2 : canonicalTower? r dir (base.mapEmb f) with
    | none => rw [h1, h2] at ht; cases ht
    | some t' =>
      rw [h1, h2] at ht
      exact ofTowerStage?_mapEmb pol hlaws dir f depth origin base t t' ht

/-- 任意深度规范塔分解在序对偶下产生主线 `IsDualDecomp` 成对分解。 -/
theorem decompAtDepth?_dual {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat) (base : AltSeq P) :
    match decompAtDepth? pol r dir depth origin base,
          decompAtDepth? pol r dir depth origin (dualAltSeq base) with
    | none, none => True
    | some d, some d' => IsDualDecomp d d'
    | _, _ => False := by
  unfold decompAtDepth?
  have ht := canonicalTower?_dual_rel hlaws dir base
  cases h1 : canonicalTower? r dir base with
  | none =>
    cases h2 : canonicalTower? r dir (dualAltSeq base) with
    | none => trivial
    | some _ => rw [h1, h2] at ht; cases ht
  | some t =>
    cases h2 : canonicalTower? r dir (dualAltSeq base) with
    | none => rw [h1, h2] at ht; cases ht
    | some t' =>
      rw [h1, h2] at ht
      exact ofTowerStage?_dual pol hlaws dir depth origin base t t' ht

/-! ## 三、严格保序嵌入下的全套信号不变性 -/

private theorem recent_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (since cut : Nat) :
    d'.recent since cut = (d.recent since cut).map (centerMapEmb f) := by
  unfold Decomposition.recent
  rw [h.centersEq, List.filter_map, List.getLast?_map]
  rfl

private theorem prices?_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (i : Nat) :
    d'.prices? i = (d.prices? i).map (fun p => (f.apply p.1, f.apply p.2)) := by
  unfold Decomposition.prices?
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  by_cases hi : i < d.steps.length
  · have hi' : i < d'.steps.length := by omega
    simp only [hi, hi', ↓reduceDIte, Option.map_some]
    have hp1 := (d.ledger.price ⟨i, hi⟩).bound
    have hp2 := (d'.ledger.price ⟨i, hi'⟩).bound
    have hstep : d'.steps[i]'hi' = (d.steps[i]'hi).mapEmb f := by
      have hg : d'.steps[i]? = (d.steps[i]?).map (Seg.mapEmb f) := by
        rw [h.stepsEq, List.getElem?_map]
      simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some,
        Option.some.injEq] at hg
      exact hg
    rw [hp2.1, hp2.2, hp1.1, hp1.2, hstep]
    rfl
  · have hi' : ¬ (i < d'.steps.length) := by omega
    simp only [hi, hi', ↓reduceDIte, Option.map_none]

private theorem extendsWith_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (z : Center P) (s : Seg P) :
    (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by
  unfold Center.extendsWith
  rw [centerMapEmb_core f z]
  exact mapBarEmb_overlaps f z.core s.range

private theorem ahead_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (side : Dir) (x y : P) :
    ahead side (f.apply x) (f.apply y) = ahead side x y := by
  cases side <;> simp [ahead, emb_lt_iff f]

private theorem edge_mapBarEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (side : Dir) (b : Bar P) :
    edge side (mapBarEmb f b) = f.apply (edge side b) := by
  cases side <;> rfl

/-- `phaseAt` 在严格保序嵌入分解下不变。 -/
theorem phaseAt_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    phaseAt d' cut = phaseAt d cut := by
  unfold phaseAt
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  rw [h.originEq, hlen, recent_mapEmb h]
  by_cases hbd : (cut < d.origin || d.steps.length < cut) = true
  · simp [hbd]
  · have hbdf : (cut < d.origin || d.steps.length < cut) = false := Bool.eq_false_iff.mpr hbd
    simp only [hbdf, Bool.false_eq_true, ↓reduceIte]
    cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      simp only [Option.map_some, centerMapEmb_stop]
      by_cases hcz : cut ≤ z.stop
      · simp [hcz]
      · simp only [hcz, ↓reduceIte, h.stepsEq, List.getElem?_map]
        cases d.steps[cut - 1]? with
        | none => rfl
        | some s =>
          simp only [Option.map_some]
          by_cases he : z.extendsWith s
          · have he' := (extendsWith_mapEmb f z s).mpr he
            simp only [he, he', ↓reduceIte]
          · have he' : ¬ (centerMapEmb f z).extendsWith (s.mapEmb f) :=
              fun hc => he ((extendsWith_mapEmb f z s).mp hc)
            simp only [he, he', ↓reduceIte]

private theorem thirdShapeAt_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (z : Center P) (side : Dir) (xs : List (Seg P)) (k : Nat) :
    (centerMapEmb f z).thirdShapeAt side (xs.map (Seg.mapEmb f)) k = z.thirdShapeAt side xs k := by
  unfold Center.thirdShapeAt
  have hex : (xs.map (Seg.mapEmb f)).extract (centerMapEmb f z).start (centerMapEmb f z).stop =
      (centerMapEmb f z).cover ↔ xs.extract z.start z.stop = z.cover := by
    rw [centerMapEmb_start, centerMapEmb_stop, centerMapEmb_cover, extract_map]
    exact ⟨fun h => List.map_injective_iff.mpr (segMapEmb_inj f) h,
           fun h => congrArg (List.map (Seg.mapEmb f)) h⟩
  rw [decide_eq_decide.mpr hex]
  simp only [List.getElem?_map, centerMapEmb_stop]
  cases xs[k]? with
  | none => simp
  | some leave =>
    cases xs[k + 1]? with
    | none => simp
    | some back =>
      simp only [Option.map_some]
      have hlu : (centerMapEmb f z).leavesUp (leave.mapEmb f) ↔ z.leavesUp leave := by
        simp only [Center.leavesUp, strictAbove, centerMapEmb_core, mapBarEmb, Seg.mapEmb, emb_lt_iff f]
      have hld : (centerMapEmb f z).leavesDown (leave.mapEmb f) ↔ z.leavesDown leave := by
        simp only [Center.leavesDown, strictBelow, centerMapEmb_core, mapBarEmb, Seg.mapEmb, emb_lt_iff f]
      have hlu2 : (centerMapEmb f z).leavesUp (back.mapEmb f) ↔ z.leavesUp back := by
        simp only [Center.leavesUp, strictAbove, centerMapEmb_core, mapBarEmb, Seg.mapEmb, emb_lt_iff f]
      have hld2 : (centerMapEmb f z).leavesDown (back.mapEmb f) ↔ z.leavesDown back := by
        simp only [Center.leavesDown, strictBelow, centerMapEmb_core, mapBarEmb, Seg.mapEmb, emb_lt_iff f]
      have htb : (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
          z.thirdBuyEvent leave back := by
        unfold Center.thirdBuyEvent
        rw [centerMapEmb_core, hlu2]
        simp only [mapBarEmb, Seg.mapEmb, emb_lt_iff f]
      have hts : (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
          z.thirdSellEvent leave back := by
        unfold Center.thirdSellEvent
        rw [centerMapEmb_core, hld2]
        simp only [mapBarEmb, Seg.mapEmb, emb_lt_iff f]
      cases side with
      | up => rw [decide_eq_decide.mpr hlu, decide_eq_decide.mpr htb]
      | down => rw [decide_eq_decide.mpr hld, decide_eq_decide.mpr hts]

private theorem thirdAt_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (z : Center P) (side : Dir) (xs : List (Seg P)) (k : Nat) :
    (centerMapEmb f z).thirdAt side (xs.map (Seg.mapEmb f)) k = z.thirdAt side xs k := by
  unfold Center.thirdAt Center.firstShapeIndex?
  simp only [centerMapEmb_start, centerMapEmb_stop]
  have hfn : (centerMapEmb f z).thirdShapeAt side (xs.map (Seg.mapEmb f)) = z.thirdShapeAt side xs := by
    funext m; exact thirdShapeAt_mapEmb f z side xs m
  rw [hfn]
  rfl

/-- `thirdGeometry` 在严格保序嵌入分解下不变。 -/
theorem thirdGeometry_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (side : Dir) (cut : Nat) :
    thirdGeometry d' side cut = thirdGeometry d side cut := by
  unfold thirdGeometry
  by_cases hc : cut < 2
  · simp [hc]
  · simp only [hc, ↓reduceIte, h.originEq, recent_mapEmb h, prices?_mapEmb h]
    cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      cases d.prices? (cut - 2) with
      | none => rfl
      | some pr =>
        rcases pr with ⟨entry, exit⟩
        simp only [Option.map_some, h.stepsEq, thirdAt_mapEmb f, centerMapEmb_stop, centerMapEmb_start]
        by_cases heq : (cut - 2 == z.stop) = true
        · simp [heq]
        · have heqf : (cut - 2 == z.stop) = false := Bool.eq_false_iff.mpr heq
          simp only [heqf, Bool.false_eq_true, ↓reduceIte]
          rw [h.stepsEq, extract_map]
          cases d.steps.extract z.start (cut - 2) with
          | nil => rfl
          | cons a prior =>
            simp only [List.map_cons]
            have hmapR : (prior.map (Seg.mapEmb f)).map Seg.range =
                (prior.map Seg.range).map (mapBarEmb f) := by
              rw [List.map_map, List.map_map]; rfl
            have ha : (a.mapEmb f).range = mapBarEmb f a.range := rfl
            rw [hmapR, ha, mapBarEmb_hullInterval f a.range (prior.map Seg.range)]
            simp only [mapBarEmb, f.le_iff]

/-- `thirdPoint` 在严格保序嵌入分解下不变。 -/
theorem thirdPoint_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (side : Dir) (cut : Nat) :
    thirdPoint d' side cut = thirdPoint d side cut := by
  unfold thirdPoint
  rw [thirdGeometry_mapEmb h, phaseAt_mapEmb h, phaseAt_mapEmb h]

/-- 三类买点在严格保序嵌入分解下不变。 -/
theorem isThirdBuy_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    isThirdBuy d' cut = isThirdBuy d cut := by
  unfold isThirdBuy
  rw [h.depthEq, thirdPoint_mapEmb h]

/-- 三类卖点在严格保序嵌入分解下不变。 -/
theorem isThirdSell_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    isThirdSell d' cut = isThirdSell d cut := by
  unfold isThirdSell
  rw [h.depthEq, thirdPoint_mapEmb h]

/-- 类三买在严格保序嵌入分解下不变。 -/
theorem isPseudoThirdBuy_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    isPseudoThirdBuy d' cut = isPseudoThirdBuy d cut := by
  unfold isPseudoThirdBuy
  rw [h.depthEq, thirdPoint_mapEmb h]

/-- 类三卖在严格保序嵌入分解下不变。 -/
theorem isPseudoThirdSell_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    isPseudoThirdSell d' cut = isPseudoThirdSell d cut := by
  unfold isPseudoThirdSell
  rw [h.depthEq, thirdPoint_mapEmb h]

/-- 在线中枢震荡点在严格保序嵌入分解下不变。 -/
theorem oscillationPoint_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (side : Dir) (cut : Nat) :
    oscillationPoint d' side cut = oscillationPoint d side cut := by
  unfold oscillationPoint
  rw [phaseAt_mapEmb h, h.originEq, recent_mapEmb h, h.stepsEq, List.getElem?_map, prices?_mapEmb h]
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
        simp only [Option.map_some, centerMapEmb_core, edge_mapBarEmb f, ahead_mapEmb f]
        have hdir : (a.mapEmb f).dir = a.dir := rfl
        have h1 : decide ((a.mapEmb f).dir = side.flip ∧ (centerMapEmb f z).extendsWith (a.mapEmb f)) =
            decide (a.dir = side.flip ∧ z.extendsWith a) :=
          decide_eq_decide.mpr (and_congr (by rw [hdir]) (extendsWith_mapEmb f z a))
        rw [h1]

/-- 确认震荡买点在严格保序嵌入分解下不变。 -/
theorem isConfirmedOscillationBuy_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    isConfirmedOscillationBuy d' cut = isConfirmedOscillationBuy d cut := by
  unfold isConfirmedOscillationBuy isOscillationBuy
  rw [oscillationPoint_mapEmb h, h.stepsEq, List.getElem?_map]
  cases d.steps[cut]? <;> rfl

/-- 确认震荡卖点在严格保序嵌入分解下不变。 -/
theorem isConfirmedOscillationSell_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    isConfirmedOscillationSell d' cut = isConfirmedOscillationSell d cut := by
  unfold isConfirmedOscillationSell isOscillationSell
  rw [oscillationPoint_mapEmb h, h.stepsEq, List.getElem?_map]
  cases d.steps[cut]? <;> rfl

private theorem zZone_hull_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (z : Center P) :
    (centerMapEmb f z).zZone.hull = mapBarEmb f z.zZone.hull := by
  have hzsegs : (centerMapEmb f z).zSegs = z.zSegs.map (Seg.mapEmb f) := by
    unfold Center.zSegs
    rw [centerMapEmb_cover, List.filter_map]
    rfl
  have hstep : ∀ (xs : List (Seg P)) (acc : CoreHull P) (acc' : CoreHull Q),
      acc'.hull = mapBarEmb f acc.hull →
      ((xs.map (Seg.mapEmb f)).foldl
        (fun x s => ⟨x.core,
          ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
            le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩)
        acc').hull =
      mapBarEmb f ((xs.foldl
        (fun x s => ⟨x.core,
          ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
            le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩)
        acc).hull) := by
    intro xs
    induction xs with
    | nil => intro acc acc' h; exact h
    | cons s ss ih =>
      intro acc acc' h
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      exact bar_ext
        (by simp only [mapBarEmb, h, Seg.mapEmb, emb_min f])
        (by simp only [mapBarEmb, h, Seg.mapEmb, emb_max f])
  unfold Center.zZone
  rw [hzsegs]
  exact hstep z.zSegs _ _ (centerMapEmb_core f z)

private theorem classifyTrend_mapEmb_eq {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) {xs : List (Seg P)} {xs' : List (Seg Q)}
    (b : Finished xs) (b' : Finished xs')
    (hcs : b'.centers = b.centers.map (centerMapEmb f)) :
    classifyTrend b' = classifyTrend b := by
  unfold classifyTrend
  rw [hcs]
  cases hc : b.centers with
  | nil => rfl
  | cons z0 zs =>
    cases zs with
    | nil => rfl
    | cons z1 rest =>
      simp only [List.map_cons, List.tail_cons]
      have hup : ∀ (l1 l2 : List (Center P)),
          ((l1.map (centerMapEmb f)).zip (l2.map (centerMapEmb f))).all
            (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) =
          (l1.zip l2).all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) := by
        intro l1; induction l1 with
        | nil => intro l2; rfl
        | cons x xs ih =>
          intro l2; cases l2 with
          | nil => rfl
          | cons y ys =>
            simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih ys,
              zZone_hull_mapEmb f]
            congr 1
            exact decide_eq_decide.mpr (by simp only [gapUp, mapBarEmb, emb_lt_iff f])
      have hdn : ∀ (l1 l2 : List (Center P)),
          ((l1.map (centerMapEmb f)).zip (l2.map (centerMapEmb f))).all
            (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) =
          (l1.zip l2).all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) := by
        intro l1; induction l1 with
        | nil => intro l2; rfl
        | cons x xs ih =>
          intro l2; cases l2 with
          | nil => rfl
          | cons y ys =>
            simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih ys,
              zZone_hull_mapEmb f]
            congr 1
            exact decide_eq_decide.mpr (by simp only [gapDown, mapBarEmb, emb_lt_iff f])
      refine ite_congr (congrArg (· = true) (hup (z0 :: z1 :: rest) (z1 :: rest)))
        (fun _ => rfl)
        (fun _ => ite_congr (congrArg (· = true) (hdn (z0 :: z1 :: rest) (z1 :: rest)))
          (fun _ => rfl) (fun _ => rfl))

/-- 一类买卖点在严格保序嵌入分解且力度判据对应相等时不变。 -/
theorem firstPoint_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d')
    {judgeP : StrengthJudge P} {judgeQ : StrengthJudge Q}
    (hjudge : ∀ z i j, judgeQ d' (centerMapEmb f z) i j = judgeP d z i j)
    (side : Dir) (cut : Nat) :
    firstPoint d' judgeQ side cut = firstPoint d judgeP side cut := by
  unfold firstPoint
  dsimp only
  rw [h.originEq, phaseAt_mapEmb h]
  congr 1
  have hany : ∀ (l : List Nat) (p q : Nat → Bool), (∀ x, p x = q x) → l.any p = l.any q := by
    intro l p q hpq
    induction l with
    | nil => rfl
    | cons a as ih => simp only [List.any_cons, hpq a, ih]
  have hloop : ∀ (bs' : List (Finished d'.steps)) (bs : List (Finished d.steps)),
      bs'.map (fun b => (b.first, b.stop, b.centers)) =
        bs.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f))) →
      (bs'.any fun b => decide (b.stop = cut ∧ classifyTrend b = some (match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) &&
        match b.centers.reverse, d'.closingDir? (cut - 1), d'.prices? (cut - 1) with
        | z :: prev :: _, some closing, some (_, lastPrice) =>
          decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
            firstExit z side.flip lastPrice &&
            (List.range (z.start - prev.stop)).any fun n =>
              (d'.steps[prev.stop + n]?).any fun connector =>
                decide (connector.dir = closing) && judgeQ d' z (prev.stop + n) (cut - 1)
        | _, _, _ => false) =
      (bs.any fun b => decide (b.stop = cut ∧ classifyTrend b = some (match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) &&
        match b.centers.reverse, d.closingDir? (cut - 1), d.prices? (cut - 1) with
        | z :: prev :: _, some closing, some (_, lastPrice) =>
          decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
            firstExit z side.flip lastPrice &&
            (List.range (z.start - prev.stop)).any fun n =>
              (d.steps[prev.stop + n]?).any fun connector =>
                decide (connector.dir = closing) && judgeP d z (prev.stop + n) (cut - 1)
        | _, _, _ => false) := by
    intro bs'
    induction bs' with
    | nil =>
      intro bs hcomp; cases bs with
      | nil => rfl
      | cons _ _ => simp at hcomp
    | cons b' rest' ih =>
      intro bs hcomp; cases bs with
      | nil => simp at hcomp
      | cons b rest =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hcomp
        rcases hcomp with ⟨⟨_, hstop, hcs⟩, htail⟩
        simp only [List.any_cons]
        refine congrArg₂ (· || ·) ?_ (ih rest htail)
        have htr : classifyTrend b' = classifyTrend b := classifyTrend_mapEmb_eq f b b' hcs
        rw [hstop, htr, h.closingEq, prices?_mapEmb h, hcs, ← List.map_reverse]
        congr 1
        cases b.centers.reverse with
        | nil => rfl
        | cons z tl =>
          cases tl with
          | nil => rfl
          | cons prev _ =>
            cases d.closingDir? (cut - 1) with
            | none => rfl
            | some closing =>
              cases d.prices? (cut - 1) with
              | none => rfl
              | some pr =>
                rcases pr with ⟨_, lastPrice⟩
                simp only [List.map_cons, Option.map_some, centerMapEmb_stop, centerMapEmb_start,
                  firstExit, centerMapEmb_core, edge_mapBarEmb f, ahead_mapEmb f, h.stepsEq]
                congr 1
                apply hany
                intro n
                simp only [List.getElem?_map, hjudge z (prev.stop + n) (cut - 1)]
                cases d.steps[prev.stop + n]? <;> rfl
  exact hloop d'.ledger.completed d.ledger.completed h.completedEq

/-- 二类买卖点强弱分级在严格保序嵌入分解且力度判据对应相等时不变。 -/
theorem secondStrength?_mapEmb {P Q : Type} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d')
    {judgeP : StrengthJudge P} {judgeQ : StrengthJudge Q}
    (hjudge : ∀ z i j, judgeQ d' (centerMapEmb f z) i j = judgeP d z i j)
    (side : Dir) (cut : Nat) :
    secondStrength? d' judgeQ side cut = secondStrength? d judgeP side cut := by
  unfold secondStrength?
  rw [firstPoint_mapEmb h hjudge, phaseAt_mapEmb h]
  by_cases hc : (cut < 3 || !firstPoint d judgeP side (cut - 2) || phaseAt d cut != some Phase.transition) = true
  · simp [hc]
  · have hcf : (cut < 3 || !firstPoint d judgeP side (cut - 2) || phaseAt d cut != some Phase.transition) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, h.stepsEq, List.getElem?_map,
      prices?_mapEmb h, recent_mapEmb h]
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
              rcases pr1 with ⟨_, fp⟩
              rcases pr2 with ⟨_, sp⟩
              simp only [Option.map_some, bind, Option.bind, Seg.mapEmb, centerMapEmb_core,
                edge_mapBarEmb f, ahead_mapEmb f]

/-! ## 四、序对偶下的阶段与在线震荡点补齐（其余直接引用主线 `SignalBasics`） -/

/-- `phaseAt` 在序对偶分解 `IsDualDecomp` 下不变。 -/
theorem phaseAt_dual {P : Type u} [LinearOrder P]
    {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    phaseAt d' cut = phaseAt d cut := by
  unfold phaseAt
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  have hrec : d'.recent d.origin cut = (d.recent d.origin cut).map Center.dual := by
    unfold Decomposition.recent
    rw [h.centersEq, List.filter_map, List.getLast?_map]; rfl
  rw [h.originEq, hlen, hrec]
  by_cases hbd : (cut < d.origin || d.steps.length < cut) = true
  · simp [hbd]
  · have hbdf : (cut < d.origin || d.steps.length < cut) = false := Bool.eq_false_iff.mpr hbd
    simp only [hbdf, Bool.false_eq_true, ↓reduceIte]
    cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      simp only [Option.map_some, dual_stop]
      by_cases hcz : cut ≤ z.stop
      · simp [hcz]
      · simp only [hcz, ↓reduceIte, h.stepsEq, List.getElem?_map]
        cases d.steps[cut - 1]? with
        | none => rfl
        | some s =>
          simp only [Option.map_some]
          have hext : z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by
            unfold Center.extendsWith
            rw [dual_core z]
            exact dualBar_overlaps z.core s.range
          by_cases he : z.extendsWith s
          · have he' := hext.mpr he
            simp only [he, he', ↓reduceIte]
          · have he' : ¬ z.dual.extendsWith (dualSeg s) := fun hc => he (hext.mp hc)
            simp only [he, he', ↓reduceIte]

/-- 在线震荡点在序对偶分解下严格镜像翻转买卖方向。 -/
theorem oscillationPoint_dual {P : Type u} [LinearOrder P]
    {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (side : Dir) (cut : Nat) :
    oscillationPoint d' side.flip cut = oscillationPoint d side cut := by
  unfold oscillationPoint
  have hrec : d'.recent d.origin cut = (d.recent d.origin cut).map Center.dual := by
    unfold Decomposition.recent
    rw [h.centersEq, List.filter_map, List.getLast?_map]; rfl
  have hpr : d'.prices? (cut - 1) = (d.prices? (cut - 1)).map
      (fun p => (OrderDual.toDual p.1, OrderDual.toDual p.2)) := by
    unfold Decomposition.prices?
    have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
    by_cases hi : cut - 1 < d.steps.length
    · have hi' : cut - 1 < d'.steps.length := by omega
      simp only [hi, hi', ↓reduceDIte, Option.map_some]
      have hp1 := (d.ledger.price ⟨cut - 1, hi⟩).bound
      have hp2 := (d'.ledger.price ⟨cut - 1, hi'⟩).bound
      have hstep : d'.steps[cut - 1]'hi' = dualSeg (d.steps[cut - 1]'hi) := by
        have hg : d'.steps[cut - 1]? = (d.steps[cut - 1]?).map dualSeg := by
          rw [h.stepsEq, List.getElem?_map]
        simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some,
          Option.some.injEq] at hg
        exact hg
      rw [hp2.1, hp2.2, hp1.1, hp1.2, hstep]; rfl
    · have hi' : ¬ (cut - 1 < d'.steps.length) := by omega
      simp only [hi, hi', ↓reduceDIte, Option.map_none]
  rw [phaseAt_dual h, h.originEq, hrec, h.stepsEq, List.getElem?_map, hpr]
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
        simp only [Option.map_some]
        have hdir : (dualSeg a).dir = side.flip.flip ↔ a.dir = side.flip := by
          simp only [dualSeg, Chan.Proofs.InterfaceLaws.dir_flip_inj]
        have hext : z.dual.extendsWith (dualSeg a) ↔ z.extendsWith a := by
          unfold Center.extendsWith; rw [dual_core z]; exact dualBar_overlaps z.core a.range
        have hedge : edge side.flip.flip z.dual.core = OrderDual.toDual (edge side.flip z.core) := by
          rw [dual_core z]; cases side <;> rfl
        have hahead : ahead side.flip (OrderDual.toDual p) (OrderDual.toDual (edge side.flip z.core)) =
            ahead side p (edge side.flip z.core) := by
          cases side <;> simp [ahead, Dir.flip, OrderDual.toDual_lt_toDual] <;> rfl
        rw [hedge, hahead]
        have h1 : decide ((dualSeg a).dir = side.flip.flip ∧ z.dual.extendsWith (dualSeg a)) =
            decide (a.dir = side.flip ∧ z.extendsWith a) :=
          decide_eq_decide.mpr (and_congr hdir hext)
        rw [h1]

/-! ## 五、K5 下单位置不变性与 K 线层端到端汇总定理 -/

/-- **K5 核心引理（保序嵌入）**：严格保序嵌入下的成对分解在每一切点对应相同的原始 K 线跨度。 -/
theorem orderBarSpan?_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    orderBarSpan? d' cut = orderBarSpan? d cut := by
  unfold orderBarSpan?
  by_cases hc : cut = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte, h.stepsEq, List.getElem?_map, Option.map_map]
    cases d.steps[cut - 1]? <;> rfl

/-- **K5 核心引理（保序嵌入落单下标）**：严格保序嵌入下的成对分解在每一切点落在同一根原始 K 线下标上。 -/
theorem orderBarLast?_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    {f : OrderEmb P Q} {d : Decomposition P} {d' : Decomposition Q}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    orderBarLast? d' cut = orderBarLast? d cut := by
  unfold orderBarLast?
  rw [orderBarSpan?_mapEmb h]

/-- **K5 核心引理（序对偶）**：序对偶成对分解在每一切点对应相同的原始 K 线跨度与落单 K 线下标。 -/
theorem orderBarLast?_dual {P : Type u} [LinearOrder P]
    {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    orderBarLast? d' cut = orderBarLast? d cut := by
  unfold orderBarLast? orderBarSpan?
  by_cases hc : cut = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte, h.stepsEq, List.getElem?_map, Option.map_map]
    cases d.steps[cut - 1]? <;> rfl

/-- **K1 端到端全链路主定理（K 线 → 线段 → 规范塔 → 信号 → K5 下单位置）**：
若期权 K 线是正股 K 线在同一个严格保序嵌入 `f : OrderEmb P Q` 下的像，则两张图经 `segmentBase`
与任意满足 `InterfaceLaws` 的块规则在任意层深 `depth`、观察起点 `origin` 下：
1. 规范塔全层切点表 `canonicalCuts` 逐层相等；
2. 经 `decompAtDepth?` 所得分解成对满足 `IsEmbDecomp f`，从而阶段 `phaseAt`、三买/三卖、
   类三买/类三卖、在线与确认震荡买卖点以及 K5 落单原始 K 线下标 `orderBarLast?` 在每一切点完全相同。 -/
theorem kline_orderEmb_full_invariance {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (policy : InitIncludePolicy) (pr : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat) (xs : List (Bar P)) :
    let baseP := ((segmentBase policy pr start cfg).build xs).seq
    let baseQ := ((segmentBase policy pr start cfg).build (xs.map (mapBarEmb f))).seq
    canonicalCuts r dir baseQ = canonicalCuts r dir baseP ∧
    match decompAtDepth? pol r dir depth origin baseP,
          decompAtDepth? pol r dir depth origin baseQ with
    | none, none => True
    | some d, some d' =>
        IsEmbDecomp f d d' ∧
        ∀ cut,
          phaseAt d' cut = phaseAt d cut ∧
          isThirdBuy d' cut = isThirdBuy d cut ∧
          isThirdSell d' cut = isThirdSell d cut ∧
          isPseudoThirdBuy d' cut = isPseudoThirdBuy d cut ∧
          isPseudoThirdSell d' cut = isPseudoThirdSell d cut ∧
          isOscillationBuy d' cut = isOscillationBuy d cut ∧
          isOscillationSell d' cut = isOscillationSell d cut ∧
          isConfirmedOscillationBuy d' cut = isConfirmedOscillationBuy d cut ∧
          isConfirmedOscillationSell d' cut = isConfirmedOscillationSell d cut ∧
          orderBarLast? d' cut = orderBarLast? d cut
    | _, _ => False := by
  dsimp only
  rw [segmentBase_mapEmb f policy pr start cfg xs]
  refine ⟨canonicalCuts_mapEmb hlaws dir f _, ?_⟩
  have hd := decompAtDepth?_mapEmb pol hlaws dir f depth origin
    (((segmentBase policy pr start cfg).build xs).seq)
  cases h1 : decompAtDepth? pol r dir depth origin (((segmentBase policy pr start cfg).build xs).seq) with
  | none =>
    cases h2 : decompAtDepth? pol r dir depth origin ((((segmentBase policy pr start cfg).build xs).seq).mapEmb f) with
    | none => trivial
    | some _ => rw [h1, h2] at hd; cases hd
  | some d =>
    cases h2 : decompAtDepth? pol r dir depth origin ((((segmentBase policy pr start cfg).build xs).seq).mapEmb f) with
    | none => rw [h1, h2] at hd; cases hd
    | some d' =>
      rw [h1, h2] at hd
      refine ⟨hd, fun cut => ⟨phaseAt_mapEmb hd cut, isThirdBuy_mapEmb hd cut, isThirdSell_mapEmb hd cut,
        isPseudoThirdBuy_mapEmb hd cut, isPseudoThirdSell_mapEmb hd cut,
        oscillationPoint_mapEmb hd .up cut, oscillationPoint_mapEmb hd .down cut,
        isConfirmedOscillationBuy_mapEmb hd cut, isConfirmedOscillationSell_mapEmb hd cut,
        orderBarLast?_mapEmb hd cut⟩⟩

/-- **K2 端到端全链路对偶主定理（严格单调减映射 = 序对偶 ∘ 严格单调增）**：
若看跌期权 K 线由正股 K 线经序对偶 `dualBar` 再复合任意严格保序嵌入 `g : OrderEmb (OrderDual P) Q`
得到（即任意严格单调减函数 `S ↦ g (toDual S)` 并高低互换），在翻转初始包含方向后：
1. 规范塔全层切点表 `canonicalCuts` 逐层相等；
2. 每一层深、每一切点的阶段 `phaseAt` 与 K5 下单原始 K 线下标 `orderBarLast?` 相同，
   且正股的三买/三卖、类三买/类三卖、震荡买/卖、确认震荡买/卖分别严格对应看跌图的三卖/三买、
   类三卖/类三买、震荡卖/买、确认震荡卖/买。 -/
theorem kline_strictAnti_full_mirror {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (g : OrderEmb (OrderDual P) Q) (policy : InitIncludePolicy) (pr : PenRule)
    (start : Nat) (cfg : SegRuleConfig) (pol : CenterPolicy)
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat) (xs : List (Bar P)) :
    let baseP := ((segmentBase policy pr start cfg).build xs).seq
    let baseQ := ((segmentBase ⟨policy.initial.flip⟩ pr start cfg).build
      (xs.map (fun b => mapBarEmb g (dualBar b)))).seq
    canonicalCuts r dir baseQ = canonicalCuts r dir baseP ∧
    match decompAtDepth? pol r dir depth origin baseP,
          decompAtDepth? pol r dir depth origin baseQ with
    | none, none => True
    | some d, some d' =>
        ∀ cut,
          phaseAt d' cut = phaseAt d cut ∧
          isThirdBuy d' cut = isThirdSell d cut ∧
          isThirdSell d' cut = isThirdBuy d cut ∧
          isPseudoThirdBuy d' cut = isPseudoThirdSell d cut ∧
          isPseudoThirdSell d' cut = isPseudoThirdBuy d cut ∧
          isOscillationBuy d' cut = isOscillationSell d cut ∧
          isOscillationSell d' cut = isOscillationBuy d cut ∧
          isConfirmedOscillationBuy d' cut = isConfirmedOscillationSell d cut ∧
          isConfirmedOscillationSell d' cut = isConfirmedOscillationBuy d cut ∧
          orderBarLast? d' cut = orderBarLast? d cut
    | _, _ => False := by
  dsimp only
  have hmap : xs.map (fun b => mapBarEmb g (dualBar b)) = (xs.map dualBar).map (mapBarEmb g) := by
    rw [List.map_map]; rfl
  rw [hmap, segmentBase_mapEmb g ⟨policy.initial.flip⟩ pr start cfg (xs.map dualBar),
    segmentBase_dual policy pr start cfg xs]
  set baseP := ((segmentBase policy pr start cfg).build xs).seq
  refine ⟨by rw [canonicalCuts_mapEmb hlaws dir g, canonicalCuts_dual hlaws dir baseP], ?_⟩
  have hdu := decompAtDepth?_dual pol hlaws dir depth origin baseP
  have hmb := decompAtDepth?_mapEmb pol hlaws dir g depth origin (dualAltSeq baseP)
  cases h1 : decompAtDepth? pol r dir depth origin baseP with
  | none =>
    cases h2 : decompAtDepth? pol r dir depth origin (dualAltSeq baseP) with
    | none =>
      cases h3 : decompAtDepth? pol r dir depth origin ((dualAltSeq baseP).mapEmb g) with
      | none => trivial
      | some _ => rw [h2, h3] at hmb; cases hmb
    | some _ => rw [h1, h2] at hdu; cases hdu
  | some d =>
    cases h2 : decompAtDepth? pol r dir depth origin (dualAltSeq baseP) with
    | none => rw [h1, h2] at hdu; cases hdu
    | some dMid =>
      cases h3 : decompAtDepth? pol r dir depth origin ((dualAltSeq baseP).mapEmb g) with
      | none => rw [h2, h3] at hmb; cases hmb
      | some d' =>
        rw [h1, h2] at hdu
        rw [h2, h3] at hmb
        intro cut
        have ht := isThirdBuy_mirror hdu cut
        have hpt := isPseudoThirdBuy_mirror hdu cut
        have hc1 := isConfirmedOscillation_mirror hdu cut
        refine ⟨(phaseAt_mapEmb hmb cut).trans (phaseAt_dual hdu cut),
          (isThirdBuy_mapEmb hmb cut).trans ht.2,
          (isThirdSell_mapEmb hmb cut).trans ht.1,
          (isPseudoThirdBuy_mapEmb hmb cut).trans hpt.2,
          (isPseudoThirdSell_mapEmb hmb cut).trans hpt.1,
          (oscillationPoint_mapEmb hmb .up cut).trans (oscillationPoint_dual hdu .down cut),
          (oscillationPoint_mapEmb hmb .down cut).trans (oscillationPoint_dual hdu .up cut),
          (isConfirmedOscillationBuy_mapEmb hmb cut).trans hc1.2,
          (isConfirmedOscillationSell_mapEmb hmb cut).trans hc1.1,
          (orderBarLast?_mapEmb hmb cut).trans (orderBarLast?_dual hdu cut)⟩

/-- **K4 / K5 公共序型端到端主定理（`SameOrderType` → 全层切点、买卖点与下单位置全一致）**：
若两张 K 线表 `xs : List (Bar P)` 与 `ys : List (Bar Q)` 端点序型相同（`SameOrderType xs ys`，
无需存在单一全局单调映射，只需任意一对端点高低相对次序不翻转），则它们经 `segmentBase` 与任意满足
`InterfaceLaws` 的块规则在任意层深 `depth`、观察起点 `origin` 下：
全层切点表、阶段、三买/三卖、类三买/类三卖、震荡买/卖、确认震荡买/卖与 K5 落单 K 线下标全部一致。 -/
theorem kline_sameOrderType_full_invariance {P Q : Type} [LinearOrder P] [LinearOrder Q]
    (policy : InitIncludePolicy) (pr : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (pol : CenterPolicy) {r : BlockRule.{0}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (depth origin : Nat)
    {xs : List (Bar P)} {ys : List (Bar Q)} (h : SameOrderType xs ys) :
    let baseP := ((segmentBase policy pr start cfg).build xs).seq
    let baseQ := ((segmentBase policy pr start cfg).build ys).seq
    canonicalCuts r dir baseQ = canonicalCuts r dir baseP ∧
    match decompAtDepth? pol r dir depth origin baseP,
          decompAtDepth? pol r dir depth origin baseQ with
    | none, none => True
    | some dP, some dQ =>
        ∀ cut,
          phaseAt dQ cut = phaseAt dP cut ∧
          isThirdBuy dQ cut = isThirdBuy dP cut ∧
          isThirdSell dQ cut = isThirdSell dP cut ∧
          isPseudoThirdBuy dQ cut = isPseudoThirdBuy dP cut ∧
          isPseudoThirdSell dQ cut = isPseudoThirdSell dP cut ∧
          isOscillationBuy dQ cut = isOscillationBuy dP cut ∧
          isOscillationSell dQ cut = isOscillationSell dP cut ∧
          isConfirmedOscillationBuy dQ cut = isConfirmedOscillationBuy dP cut ∧
          isConfirmedOscillationSell dQ cut = isConfirmedOscillationSell dP cut ∧
          orderBarLast? dQ cut = orderBarLast? dP cut
    | _, _ => False := by
  dsimp only
  obtain ⟨m, cs, f, g, hP, hQ⟩ := segmentBase_sameOrderType policy pr start cfg h
  rw [hP, hQ]
  refine ⟨by rw [canonicalCuts_mapEmb hlaws dir g, canonicalCuts_mapEmb hlaws dir f], ?_⟩
  have hf := decompAtDepth?_mapEmb pol hlaws dir f depth origin cs
  have hg := decompAtDepth?_mapEmb pol hlaws dir g depth origin cs
  cases hc : decompAtDepth? pol r dir depth origin cs with
  | none =>
    cases hp : decompAtDepth? pol r dir depth origin (cs.mapEmb f) with
    | none =>
      cases hq : decompAtDepth? pol r dir depth origin (cs.mapEmb g) with
      | none => trivial
      | some _ => rw [hc, hq] at hg; cases hg
    | some _ => rw [hc, hp] at hf; cases hf
  | some dC =>
    cases hp : decompAtDepth? pol r dir depth origin (cs.mapEmb f) with
    | none => rw [hc, hp] at hf; cases hf
    | some dP =>
      cases hq : decompAtDepth? pol r dir depth origin (cs.mapEmb g) with
      | none => rw [hc, hq] at hg; cases hg
      | some dQ =>
        rw [hc, hp] at hf
        rw [hc, hq] at hg
        intro cut
        refine ⟨(phaseAt_mapEmb hg cut).trans (phaseAt_mapEmb hf cut).symm,
          (isThirdBuy_mapEmb hg cut).trans (isThirdBuy_mapEmb hf cut).symm,
          (isThirdSell_mapEmb hg cut).trans (isThirdSell_mapEmb hf cut).symm,
          (isPseudoThirdBuy_mapEmb hg cut).trans (isPseudoThirdBuy_mapEmb hf cut).symm,
          (isPseudoThirdSell_mapEmb hg cut).trans (isPseudoThirdSell_mapEmb hf cut).symm,
          (oscillationPoint_mapEmb hg .up cut).trans (oscillationPoint_mapEmb hf .up cut).symm,
          (oscillationPoint_mapEmb hg .down cut).trans (oscillationPoint_mapEmb hf .down cut).symm,
          (isConfirmedOscillationBuy_mapEmb hg cut).trans (isConfirmedOscillationBuy_mapEmb hf cut).symm,
          (isConfirmedOscillationSell_mapEmb hg cut).trans (isConfirmedOscillationSell_mapEmb hf cut).symm,
          (orderBarLast?_mapEmb hg cut).trans (orderBarLast?_mapEmb hf cut).symm⟩

end

end ChanLab.Signal
