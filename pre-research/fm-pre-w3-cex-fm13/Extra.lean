import Chan.Defs.Path.History
import Instances
open Chan.Defs.Path FM13.Examples

def toBoolLegal {f : H → Bool} (x : PendingCandidates f [] (fun _ => True)) :
    PendingCandidates f [] (fun _ => true = true) where
  values := x.values
  unique := x.unique
  exactImage := by
    intro b
    simpa using x.exactImage b

example : ∀ b ∈ sampleCandidatesOn (fun _ => true) c [] [[],[()],[()]],
    b ∈ (toBoolLegal p0).values := by decide
example : ∀ b ∈ sampleCandidatesOn (fun _ => true) e [] [[],[()],[()]],
    b ∈ (toBoolLegal p1).values := by decide
example : (toBoolLegal p1).values ≠ sampleCandidatesOn (fun _ => true) e [] [[]] := by decide
example : @decide (LimitStableTo c (fun _ => ()) false) (by letI := s0; infer_instance)
    = decide (s0.recurrent.values = [false]) := by decide
example : @decide (LimitStableTo oddLen (fun _ => ()) true) (by letI := s1; infer_instance)
    = decide (s1.recurrent.values = [true]) := by decide

def leftImage : FiniteImage (fun _ : Bool => True) where
  values := [true,false]
  unique := by decide
  exactImage b := by cases b <;> decide
def rightImage : FiniteImage (fun _ : Bool => True) where
  values := [false,true]
  unique := by decide
  exactImage b := by cases b <;> decide
example : leftImage.values.Perm rightImage.values ∧ leftImage.values ≠ rightImage.values := by decide

example : RevisionCount.measure ([0] : List (Fin 3)) [1] ([0] : List (Fin 3)) (by decide)
    Fin.val (fun h k => some (k + h.getLastD 0)) = ⟨1,some 0⟩ := by decide
example : RevisionCount.measure [(),(),()] [()] [0,1,2] (by decide) id
    (fun h k => if k < h.length then some h.length else none) = ⟨3,some 2⟩ := by decide
example : (⟨0, some 1⟩ : RevisionCount).rewritten = 0 ∧
    (⟨0, some 1⟩ : RevisionCount).deepest ≠ none := by decide
example : let k := 3; let h := [(),(),(),(),()]
          0+k < h.length ∧ (h.take (0+k+1)).length ≠ h.length := by decide

def readsNext (h : H) (i : Nat) := decide (i+2 ≤ h.length)
example : DelayedCausal readsNext 1 := by
  intro h i hi
  have hle : i+1+1 ≤ h.length := by omega
  simp [readsNext, List.length_take, Nat.min_eq_left hle]
  omega
example : ¬ DelayedCausal readsNext 0 := by
  intro hc
  have h := hc [(),()] 0 (by decide)
  exact (by decide : readsNext ([()] : H) 0 ≠ readsNext [(),()] 0) h
