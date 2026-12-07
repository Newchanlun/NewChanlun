import Chan.Defs.Path.History
open Chan.Defs.Path
namespace FM13.Examples
abbrev H := History Unit

def c (_ : H) := false
def e (h : H) := h.isEmpty
def p0 : PendingCandidates c [] (fun _ => True) where
  values := [false]
  unique := by decide
  exactImage := by
    intro b
    constructor
    · intro hb
      exact ⟨[], trivial, by simpa [c] using (List.mem_singleton.mp hb).symm⟩
    · rintro ⟨_, _, rfl⟩
      simp [c]
def p1 : PendingCandidates e [] (fun _ => True) where
  values := [false,true]
  unique := by decide
  exactImage := by
    intro b
    cases b
    · exact ⟨fun _ => ⟨[()], trivial,rfl⟩, fun _ => by decide⟩
    · exact ⟨fun _ => ⟨[], trivial,rfl⟩, fun _ => by decide⟩

def s0 : TailSpectrum (fun n => c (List.ofFn (fun _ : Fin n => ()))) where
  recurrent := {
    values := [false]
    unique := by decide
    exactImage := by
      intro b
      constructor
      · intro hb n
        exact ⟨n, Nat.le_refl _, (List.mem_singleton.mp hb).symm⟩
      · intro hb
        obtain ⟨m,_,hm⟩ := hb 0
        simp [← hm,c] }
  confined := ⟨0, fun _ _ => by simp [c]⟩

def oddLen (h : H) := decide (h.length % 2 = 1)
def s1 : TailSpectrum (fun n => oddLen (List.ofFn (fun _ : Fin n => ()))) where
  recurrent := {
    values := [true,false]
    unique := by decide
    exactImage := by
      intro b
      cases b
      · constructor
        · intro _ n
          refine ⟨2*n, by omega, ?_⟩
          simp [oddLen]
        · intro _; decide
      · constructor
        · intro _ n
          refine ⟨2*n+1, by omega, ?_⟩
          simp [oddLen,Nat.add_mod]
        · intro _; decide }
  confined := ⟨0, fun m _ => by cases oddLen (List.ofFn (fun _ : Fin m => ())) <;> decide⟩

example : @decide (Confirmed c []) (by letI := p0; infer_instance) = true := by decide
example : @decide (Confirmed e []) (by letI := p1; infer_instance) = false := by decide
example : @decide (LimitStableTo c (fun _ => ()) false) (by letI := s0; infer_instance) = true := by decide
example : @decide (LimitStableTo oddLen (fun _ => ()) true) (by letI := s1; infer_instance) = false := by decide
end FM13.Examples
