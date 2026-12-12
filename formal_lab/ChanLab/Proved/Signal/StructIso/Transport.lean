module

public import ChanLab.Proved.Tower.RowInvariance
public import ChanLab.Proved.Signal.Certifier
public import Chan.Proofs.DirectionReadersStructure
public import Chan.Proofs.SignalBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.SymmetryBasics

/-! # 贪心选枢与分解的共同传输律（#2770）

两套旧入口有不同的具名形参、构造器和消去规则。传输证明只接收七字段构造函数，
不要求调用者换证，也不把另一套名称引入普通客户端。
-/

namespace ChanLab.Signal.CenterTransport

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics
open Chan.Proofs.DirectionReadersStructure Chan.Proofs.SignalBasics
open ChanLab.Tower

universe u

public section

theorem hlaws_rank_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (f : OrderEmb A B)
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    r.rank k (xs.map (Seg.mapEmb f)) past i j = r.rank k xs past i j := by
  have h := hlaws k xs xs f past i j
  unfold checkStageInterfaceLaws at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2.1

theorem rankDual {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    r.rank k (xs.map dualSeg) past i j = r.rank k xs past i j := by
  have h := hlaws k xs xs ⟨id, fun _ _ => Iff.rfl⟩ past i j
  unfold checkStageInterfaceLaws at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.1

theorem canSeedCenter_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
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

theorem canSeedCenter_dual {P : Type u} [LinearOrder P]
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

theorem firstSeedIn_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (xs : List (Seg P)) (pos hi : Nat) :
    firstSeedIn (xs.map (Seg.mapEmb f)) pos hi = firstSeedIn xs pos hi := by
  unfold firstSeedIn
  by_cases h : pos + 3 ≤ hi
  · simp only [h, ↓reduceIte]
    congr 1; funext s; exact canSeedCenter_mapEmb f xs s
  · simp only [h, ↓reduceIte]

theorem firstSeedIn_dual {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) (pos hi : Nat) :
    firstSeedIn (xs.map dualSeg) pos hi = firstSeedIn xs pos hi := by
  unfold firstSeedIn
  by_cases h : pos + 3 ≤ hi
  · simp only [h, ↓reduceIte]
    congr 1; funext s; exact canSeedCenter_dual xs s
  · simp only [h, ↓reduceIte]

theorem centerStop_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (pol : CenterPolicy) (f : OrderEmb P Q) (xs : List (Seg P)) (s hi : Nat) :
    centerStop pol (xs.map (Seg.mapEmb f)) s hi = centerStop pol xs s hi := by
  cases pol with
  | maxExt => simp only [centerStop, extRun_mapEmb]
  | minSeed => rfl

theorem centerStop_dual {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) (xs : List (Seg P)) (s hi : Nat) :
    centerStop pol (xs.map dualSeg) s hi = centerStop pol xs s hi := by
  cases pol with
  | maxExt => simp only [centerStop, extRun_dual]
  | minSeed => rfl

/-- 贪心中枢列在严格保序嵌入下逐枢映射。 -/
theorem mapCenters {P Q : Type u} [LinearOrder P] [LinearOrder Q]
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
          exact congrArg (centerMapEmb f z :: ·) (mapCenters pol f xs (centerStop pol xs s1 hi) hi)
        · simp only [hlt, ↓reduceDIte, List.map_nil]
termination_by hi - pos
decreasing_by omega

/-- 贪心中枢列在序对偶下逐枢对偶。 -/
theorem dualCenters {P : Type u} [LinearOrder P]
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
          exact congrArg (Center.dual z :: ·) (dualCenters pol xs (centerStop pol xs s1 hi) hi)
        · simp only [hlt, ↓reduceDIte, List.map_nil]
termination_by hi - pos
decreasing_by omega

theorem mkFinishedList_mapEmb {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (pol : CenterPolicy) (f : OrderEmb P Q) (xs : List (Seg P)) (pairs : List (Nat × Nat))
    (hp : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ xs.length)
    (hp' : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ (xs.map (Seg.mapEmb f)).length) :
    (mkFinishedList pol (xs.map (Seg.mapEmb f)) pairs hp').map (fun b => (b.first, b.stop, b.centers)) =
      (mkFinishedList pol xs pairs hp).map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f))) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [mkFinishedList, List.map_cons, mkFinished, mapCenters pol f]
    exact congrArg (_ :: ·) (ih _ _)

theorem mkFinishedList_dual {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) (xs : List (Seg P)) (pairs : List (Nat × Nat))
    (hp : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ xs.length)
    (hp' : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ (xs.map dualSeg).length) :
    (mkFinishedList pol (xs.map dualSeg) pairs hp').map (fun b => (b.first, b.stop, b.centers)) =
      (mkFinishedList pol xs pairs hp).map (fun b => (b.first, b.stop, b.centers.map Center.dual)) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [mkFinishedList, List.map_cons, mkFinished, dualCenters pol]
    exact congrArg (_ :: ·) (ih _ _)

theorem flatMap_map_of_list {α β γ δ : Type _} (ϕ : γ → δ)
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

theorem mapStage {P Q : Type u} [LinearOrder P] [LinearOrder Q]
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
        · rw [List.map_append, hlen, mapCenters pol f]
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

theorem dualStage {P : Type u} [LinearOrder P]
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
    simp only [rankDual hlaws]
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
        · rw [List.map_append, hlen, dualCenters pol]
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

/-- 同一份深度零认证证明，分别实例化原生构造器。 -/
theorem mapZero {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (f : OrderEmb P Q) (origin : Nat) (xs : List (Seg P))
    {result : Decomposition P → Decomposition Q → Prop}
    (pack : ∀ {d : Decomposition P} {e : Decomposition Q},
      e.depth = d.depth → e.steps = d.steps.map (Seg.mapEmb f) → e.marks = d.marks →
      e.origin = d.origin → e.ledger.centers = d.ledger.centers.map (centerMapEmb f) →
      e.ledger.completed.map (fun b => (b.first, b.stop, b.centers)) =
        d.ledger.completed.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f))) →
      (∀ i, e.closingDir? i = d.closingDir? i) → result d e) :
    match decompAtDepth0? pol r origin xs,
          decompAtDepth0? pol r origin (xs.map (Seg.mapEmb f)) with
    | none, none => True
    | some d, some d' => result d d'
    | _, _ => False := by
  unfold decompAtDepth0?
  dsimp only
  rw [walkRow_mapEmb hlaws 0 f xs [] 0]
  have hrel := mapStage pol hlaws f 0 origin xs (0 :: walkRow r 0 xs [] 0)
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
      refine pack rfl rfl rfl hrel.1 hrel.2.1 hrel.2.2 ?_
      intro i
      simp only [List.getElem?_map, Option.map_map]
      cases xs[i]? <;> rfl

/-- 深度 0 分解在序对偶下产生主线 `IsDualDecomp` 成对分解。 -/
theorem dualZero {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (origin : Nat) (xs : List (Seg P)) :
    match decompAtDepth0? pol r origin xs,
          decompAtDepth0? pol r origin (xs.map dualSeg) with
    | none, none => True
    | some d, some d' => IsDualDecomp d d'
    | _, _ => False := by
  unfold decompAtDepth0?
  dsimp only
  rw [walkRow_map_invariant dualSeg 0 xs (rankDual hlaws 0 xs) [] 0]
  have hrel := dualStage pol hlaws 0 origin xs (0 :: walkRow r 0 xs [] 0)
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

end

end ChanLab.Signal.CenterTransport
