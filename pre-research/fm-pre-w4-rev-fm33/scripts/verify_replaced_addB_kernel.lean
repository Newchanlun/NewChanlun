import Chan.Proofs.SegmentBasics
import ChanTest.SegmentBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses

namespace RevReplacedAddBKernel

def mkAutoFin8 (d : Dir) (v : Fin 8) (i : Nat)
    (h : if d = .up then v.val < 7 else 0 < v.val) : LocalFractal (Fin 8) :=
  match d with
  | .up => mkVertexFin .up v ⟨v.val + 1, by simp at h; omega⟩ i (by simp [Fin.lt_def])
  | .down => mkVertexFin .down v ⟨v.val - 1, by omega⟩ i (by simp at h; simp [Fin.lt_def]; omega)

def latticeFin8Fs (j : Nat) : List (LocalFractal (Fin 8)) :=
  let pref : List (LocalFractal (Fin 8)) :=
    [ mkAutoFin8 .up   ⟨0, by decide⟩ 0  (by decide)
    , mkAutoFin8 .down ⟨2, by decide⟩ 4  (by decide)
    , mkAutoFin8 .up   ⟨1, by decide⟩ 8  (by decide)
    , mkAutoFin8 .down ⟨7, by decide⟩ 12 (by decide)
    , mkAutoFin8 .up   ⟨3, by decide⟩ 16 (by decide) ]
  let rec mkLoop (idx : Nat) : Nat → List (LocalFractal (Fin 8))
    | 0 =>
      [ mkAutoFin8 .down ⟨7, by decide⟩ idx       (by decide)
      , mkAutoFin8 .up   ⟨1, by decide⟩ (idx + 4) (by decide) ]
    | k + 1 =>
      [ mkAutoFin8 .down ⟨7, by decide⟩ idx        (by decide)
      , mkAutoFin8 .up   ⟨1, by decide⟩ (idx + 4)  (by decide)
      , mkAutoFin8 .down ⟨5, by decide⟩ (idx + 8)  (by decide)
      , mkAutoFin8 .up   ⟨3, by decide⟩ (idx + 12) (by decide) ] ++ mkLoop (idx + 16) k
  pref ++ mkLoop 20 j

def latticeFin8Pens (j : Nat) : List (Pen (Fin 8)) :=
  pensFromFinVerts (latticeFin8Fs j)

/-- 内核证明替换版 `fm33_fin_case2_pending_secondStack_unbounded` 在 `N = 9`（`j = 4`）可满足，
证明替换签名非空真且无自相矛盾。 -/
theorem replaced_addB_satisfiable_N9 :
    ∃ (before after : List (Pen (Fin 8))),
      (before ++ after).IsChain penLinks ∧
      (∀ d', penGeometry d' (before ++ after)) ∧
      (∀ p ∈ before ++ after, p.range.lo < p.range.hi) ∧
      before.length = 3 ∧
      (segmentOfPens 0 none before).isSome = true ∧
      (∃ l f s t rest,
        (stdFeatureSeq .up (featureSeq .up before)).getLast? = some l ∧
        after = f :: s :: t :: rest ∧
        overlapsList f.range [s.range, t.range] ∧
        advances .up l.range.hi f.start.pivot.extreme = true ∧
        hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ ∧
        (∀ p ∈ s :: t :: rest, advances .up f.start.pivot.extreme p.stop.pivot.extreme = false)) ∧
      (∀ cfg : SegRuleConfig, segmentBreak cfg .up before after = none) ∧
      9 ≤ (fm33Case2SecondStack .up after).length := by
  refine ⟨(latticeFin8Pens 4).take 3, (latticeFin8Pens 4).drop 3, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, ?_, ?_, by decide +kernel⟩
  · show ((latticeFin8Pens 4).take 3 ++ (latticeFin8Pens 4).drop 3).IsChain (fun p q => p.stop.pivot = q.start.pivot)
    decide +kernel
  · intro d'
    unfold penGeometry penFits penNear penFar
    cases d' <;> decide +kernel
  · decide +kernel
  · have hok :
        (match (stdFeatureSeq .up (featureSeq .up ((latticeFin8Pens 4).take 3))).getLast?,
              (latticeFin8Pens 4).drop 3 with
        | some l, f :: s :: t :: rest =>
          decide (overlapsList f.range [s.range, t.range]) &&
          (advances .up l.range.hi f.start.pivot.extreme == true) &&
          decide (hasFeatureGap l ⟨f.range, ⟨((latticeFin8Pens 4).take 3).length, ((latticeFin8Pens 4).take 3).length, Nat.le_refl _⟩⟩) &&
          (s :: t :: rest).all (fun p => advances .up f.start.pivot.extreme p.stop.pivot.extreme == false)
        | _, _ => false) = true := by decide +kernel
    cases hlast : (stdFeatureSeq .up (featureSeq .up ((latticeFin8Pens 4).take 3))).getLast? with
    | none => simp [hlast] at hok
    | some l =>
      cases hafter : (latticeFin8Pens 4).drop 3 with
      | nil => simp [hlast, hafter] at hok
      | cons f r1 =>
        cases r1 with
        | nil => simp [hlast, hafter] at hok
        | cons s r2 =>
          cases r2 with
          | nil => simp [hlast, hafter] at hok
          | cons t rest =>
            rw [hlast, hafter] at hok
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
            exact ⟨l, f, s, t, rest, rfl, rfl, hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩
  · intro cfg
    cases cfg with
    | mk bc pv => cases bc <;> cases pv <;> decide +kernel

#print axioms replaced_addB_satisfiable_N9

end RevReplacedAddBKernel
