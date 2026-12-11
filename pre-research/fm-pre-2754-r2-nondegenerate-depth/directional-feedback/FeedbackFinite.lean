import FeedbackStable
import FeedbackDepth
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open R2.Directional
namespace R2.Feedback
variable {P : Type _} [LinearOrder P] {xs : List (Seg P)}

private theorem price_units {a b : Nat} {fs : List (Finished xs)} (cv : Tiled a b fs) :
    3*fs.length+a≤b := by
  induction fs generalizing a with
  | nil => change a=b at cv;simp [cv]
  | cons f fs ih =>
    obtain ⟨fa,k,cv⟩ := cv
    have rest := ih cv
    have ne : f.centers≠[] := by intro e;simp [classifyTrend,e] at k
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨lo,hi,_⟩ := f.inside z hz
    have tri : z.start+3≤z.stop := by simp [Center.stop,Center.cover]
    simp only [List.length_cons];omega

theorem factor (p : CenterPolicy) (k : Nat) {s u : Stage P} {n : Nat} (g : Good n s)
    (e : feed p k s=some u) :
    0<u.items.length ∧ 3*u.items.length≤s.items.length ∧ Good n u := by
  obtain ⟨fs,h,cv⟩ := confirmedTiling p s.items k
  have sz := price_units cv
  have endsEq : localEnds p k s = fs.map Finished.stop := ends_agree p s.items _ _ h
  have shape' := shape p k s
  cases eq : localEnds p k s with
  | nil => simp [feed,eq,project,Stage.ascend] at e
  | cons j js =>
    rw [eq] at shape'
    obtain ⟨_,_,asc,good,len⟩ := ascend_chain .firstSegment g shape'.1 shape'.2.1
    simp only [feed,eq,project,asc,Option.map_some,Option.some.injEq] at e
    subst u
    rw [eq] at endsEq
    have nfs := congrArg List.length endsEq
    simp only [List.length_map] at nfs
    have last : (j::js).getLastD 0 ∈ j::js := by
      simp only [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast (by simp : j::js≠[]),Option.getD_some];exact List.getLast_mem _
    have bd := shape'.2.1 _ (List.mem_cons_of_mem _ last)
    simp only [List.length_cons] at nfs len
    exact ⟨by dsimp;omega,by dsimp;omega,good⟩

theorem finite (p : CenterPolicy) (k d : Nat) {s u : Stage P} {n : Nat} (g : Good n s)
    (e : travel p k s d=some u) :
    3^d*u.items.length ≤ s.items.length ∧ (0<d → 0<u.items.length) := by
  induction d generalizing k s u with
  | zero => simp only [travel,Option.some.injEq] at e;subst u;simp
  | succ d ih =>
    rw [travel_snoc] at e
    cases h : travel p k s d with
    | none => simp [h] at e
    | some t =>
      simp only [h,Option.bind_some] at e
      have ⟨_,_,good,_,_,_⟩ := travel_mono p d k g g (by rfl) (by rfl) h
      have ⟨positive,bound,_⟩ := factor p (k+d) good e
      have inductionBound := (ih k g h).1
      refine ⟨?_,fun _=>positive⟩
      rw [pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left (3^d) bound).trans inductionBound

#print axioms finite
end R2.Feedback
