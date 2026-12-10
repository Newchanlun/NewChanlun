import Depth
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
namespace R2.CanonDeep
/-- 不归一化的同一替换：[a,b] 在升层后落为 [10a,10b]。 -/
def scale10 (e:E):E := (10*e.1,10*e.2)
def dec (e:E) (r:Nat) : E :=
  (10*e.1+(e.2-e.1)*tick r,10*e.1+(e.2-e.1)*tick (r+1))
def rawFine (w:Nat→E) (j:Nat) := dec (w (j/9)) (j%9)
theorem scaledSub (e:E) (r:Nat) : sub (scale10 e) r=dec e r := by
  apply Prod.ext <;> simp [sub,scale10,pt,dec] <;> ring
theorem scaleStrict {w:Nat→E} {n:Nat} (hs:Strict w n) : Strict (fun i=>scale10 (w i)) n := by
  intro i hi contra
  apply hs i hi
  change (10:ℚ)*(w i).1=10*(w i).2 at contra
  linarith
theorem decimalRestores (w:Nat→E) {n h:Nat} (hn:0<n) (hh:0<h) (hs:Strict w n) :
  let child:=st (rawFine w) (9*n) h
  let parent:=st (fun i=>scale10 (w i)) n (9*h)
  child.ascend .firstSegment (marks n (9*h)) = some (marks n 9,parent) ∧
  CertifiedStep child parent := by
  have he : rawFine w = fine (fun i=>scale10 (w i)) := by
    funext j; exact (scaledSub _ _).symm
  dsimp only; rw [he]
  exact ⟨ascendRow _ hn hh (scaleStrict hs),step _ hn hh (scaleStrict hs)⟩
#print axioms decimalRestores
#print axioms arbitraryFiniteDepth
end R2.CanonDeep
