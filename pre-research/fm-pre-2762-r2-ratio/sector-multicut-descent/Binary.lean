import Criterion
namespace Multi.Criterion
open SectorTree
variable {F I : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
def AddClosed (S : V I F → Prop) := ∀ a b, S a → S b → S (fun i => a i+b i)
omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem addMany (S : V I F → Prop) (h : AddClosed S) {n} (a : Fin (n+1) → V I F) (ha : ∀i,S (a i)) :
    S (fun t => ∑ i, a i t) := by
  induction n with
  | zero =>
    have e : (fun t => ∑ i, a i t) = a 0 := by funext t; exact Fin.sum_univ_one (fun i : Fin 1 => a i t)
    rw [e]; exact ha 0
  | succ n ih =>
    have e : (fun t => ∑ i, a i t) = (fun t => a 0 t + ∑ j : Fin (n+1), a j.succ t) := by
      funext t; rw [Fin.sum_univ_succ]
    rw [e]; exact h _ _ (ha 0) (ih (a ∘ Fin.succ) (fun j => ha j.succ))
theorem binaryIff (S : V I F → Prop) : Closed S ↔ ScaleClosed S ∧ AddClosed S := by
  constructor
  · intro h
    refine ⟨((closedIffUnitScale _).mp h).2,?_⟩
    intro a b ha hb
    let f (i : Fin 2) := if i=0 then a else b
    have hh (i) : S (f i) := by unfold f; split <;> assumption
    have raw := h (n:=1) (fun _ => 1) (fun _ => zero_lt_one) f hh
    have e : basket (fun _ : Fin 2 => (1:F)) f = (fun t => a t+b t) := by funext t; simp [f,basket,Fin.sum_univ_two]
    rw [e] at raw; exact raw
  · rintro ⟨s,h⟩ n w hw f hf
    exact addMany S h (fun i j => w i*f i j) (fun i => s _ (hw i) _ (hf i))
theorem binaryDescent (D : V I F → Prop) (d : Closed D) {A} (c : V I F → A) (k : A)
    (sc : ScaleClosed (fun v => D v ∧ c v ≠ k)) :
    Down D c k ↔ AddClosed (fun v => D v ∧ c v ≠ k) := by
  rw [descentCriterion D d, binaryIff]
  exact and_iff_right sc
end Multi.Criterion
