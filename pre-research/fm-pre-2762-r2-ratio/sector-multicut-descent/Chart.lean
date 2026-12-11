import Findings
namespace Multi.Chart
open Fast Patch QSC
def size (v : Tape) := v 96/32
def x (v : Tape) := v 180 / size v
def y (v : Tape) := v 228 / size v
def fits (v : Tape) :=
  decide (0<size v ∧ (127/4<x v ∧ x v<129/4) ∧ (127/4<y v ∧ y v<129/4)) &&
    times.all (fun i => v i == size v*boxTape (x v) (y v) i)
theorem fitsIff (v : Tape) : fits v=true ↔ Cone v := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨hr,ha,hb⟩,e⟩
    exact ⟨_,hr,_,_,ha,hb,funext (fun i => beq_iff_eq.mp (e _ (List.mem_finRange i)))⟩
  · rintro ⟨r,hr,a,b,ha,hb,rfl⟩
    let v := fun i => r*boxTape a b i
    have e : size v = r := by change (r*tape (1/2) 96)/32=r; rw [val96]; ring
    have ex : x v=a := by unfold x; rw [e]; change r*a/r=a; field_simp
    have ey : y v=b := by unfold y; rw [e]; change r*b/r=b; field_simp
    change (0<size v ∧ _ ∧ _) ∧ ∀ _ ∈ _, (v _ == size v * boxTape (x v) (y v) _) = true
    rw [e,ex,ey]; exact ⟨⟨hr,ha,hb⟩,fun _ _ => beq_self_eq_true _⟩

def read? (v : Tape) : Option Signature := if fits v then some (if strict v then tall else short) else none
theorem sound {v : Tape} {k} (h : read? v = some k) : sig v=k := by
  unfold read? at h
  split at h
  · rename_i hh
    exact (Result.rubric (fitsIff v |>.mp hh)).trans (Option.some.inj h)
  · contradiction
end Multi.Chart
