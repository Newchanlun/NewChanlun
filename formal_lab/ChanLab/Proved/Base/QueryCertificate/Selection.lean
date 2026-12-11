module

public import Chan.Proofs.PenSublist

/-! 相邻边全合法时，原生选笔栈保留全列：折栈取紧邻前驱，收尾修补不缩短原有锚链。 -/

@[expose] public section

namespace ChanLab.Base.QueryCertificate
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type} [LinearOrder P]

private def anchor (s : List (PenPivotCluster P)) :=
  (s.head?.map fun c => (c.first.1 :: c.first.2).reverse).getD []

theorem all_pivots_selected (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy)
    (h : (scanLocalFractals bars).IsChain (ValidPenPair r bars)) :
    penPivots r bars tie = scanLocalFractals bars := by
  have repair_length (tie : PenTiePolicy) (edge : LocalFractal P → LocalFractal P → Bool)
      (allP : List (LocalFractal P)) :
      ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)) (ys : List (LocalFractal P)),
        penPivots.penRepair tie edge allP prior xs = some ys → xs.length ≤ ys.length := by
    intro xs
    induction xs with
    | nil => intro _ _ h; simp [penPivots.penRepair] at h
    | cons a rest ih =>
      intro prior ys hrep
      unfold penPivots.penRepair at hrep
      dsimp only at hrep
      split at hrep
      · cases Option.some.inj hrep; simp
      · rename_i _ _ happ _
        have hnil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons _ _ => simp at happ
        subst hnil
        cases Option.some.inj hrep; simp
      · split at hrep
        · cases Option.some.inj hrep; simp
        · split at hrep
          · cases Option.some.inj hrep; simp
          · simp only [Option.map_eq_some_iff] at hrep
            obtain ⟨ys', hrep', rfl⟩ := hrep
            have := ih (some a) ys' hrep'
            simp; omega
  have saturate_length (tie : PenTiePolicy) (edge : LocalFractal P → LocalFractal P → Bool)
      (allP : List (LocalFractal P)) (fuel : Nat) (xs : List (LocalFractal P)) :
      xs.length ≤ (penPivots.saturatePivots tie edge allP fuel xs).length := by
    induction fuel generalizing xs with
    | zero => rfl
    | succ f ih =>
      unfold penPivots.saturatePivots
      split <;> rename_i h
      · exact le_rfl
      · exact (repair_length _ _ _ _ _ _ h).trans (ih _)
  have anchor_cons (r : PenRule) (bars : List (MergedBar P))
      (b : LocalFractal P) (bs pref : List (LocalFractal P)) (rest : List (PenPivotCluster P))
      (h : (b::bs).IsChain (ValidPenPair r bars)) :
      anchor (bs.foldl (penPivots.stepPivots (fun x y => decide (ValidPenPair r bars x y)))
        (⟨(b,pref),[]⟩ :: rest)) = pref.reverse ++ (b::bs) := by
    induction bs generalizing b pref rest with
    | nil => simp [anchor]
    | cons c cs ih =>
      obtain ⟨hc,ht⟩ := List.isChain_cons_cons.mp h
      have hk : c.kind ≠ b.kind := Ne.symm hc.1
      simp only [List.foldl_cons]
      have step :
          penPivots.stepPivots (fun x y => decide (ValidPenPair r bars x y))
            (⟨(b,pref),[]⟩ :: rest) c =
            ⟨(c,b::pref),[]⟩ :: ⟨(b,pref),[]⟩ :: rest := by
        simp only [penPivots.stepPivots, penPivots.equalExtreme, hk,decide_false,Bool.false_and,
          Bool.false_eq_true,ite_false,penPivots.linkPivot,List.filter_cons,decide_eq_true hc,
          ite_true,List.filter_nil,List.head?_cons,Option.map_some]
      rw [step,ih _ _ _ ht]; simp
  have hs := Chan.Proofs.PenSublist.penPivots_sublist r bars tie
  apply hs.eq_of_length_le
  let edge := fun (a b : LocalFractal P) => decide (ValidPenPair r bars a b)
  let fs := scanLocalFractals bars
  have e : anchor (fs.foldl (penPivots.stepPivots edge) []) = fs := by
    dsimp only [fs,edge]
    cases hh : scanLocalFractals bars with
    | nil => rfl
    | cons b bs =>
      exact anchor_cons r bars b bs [] [] (hh ▸ h)
  have lb := saturate_length tie edge fs (2 * fs.length ^ 2 + 1)
    (anchor (fs.foldl (penPivots.stepPivots edge) []))
  change fs.length ≤ (penPivots.saturatePivots tie edge fs (2 * fs.length ^ 2 + 1)
    (anchor (fs.foldl (penPivots.stepPivots edge) []))).length
  calc
    fs.length = (anchor (fs.foldl (penPivots.stepPivots edge) [])).length := congrArg List.length e.symm
    _ ≤ _ := lb

end ChanLab.Base.QueryCertificate
