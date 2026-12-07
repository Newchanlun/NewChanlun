import Research2555.Structure
namespace Audit2555.Agreement
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Research2555
universe u
variable {P : Type u} [LinearOrder P]
def vector (d : Decomposition P) (i : Nat) : List (Option Dir) :=
  [readOpen d i,readClose d i,readPrice d i,readOpenClose d i,readOpenPrice d i,readClosePrice d i,readAllThree d i]
/-- 有效塔段的起收皆有值，按收笔同异、净价同反或无值分六类。 -/
def row (a b : Dir) (p : Option Dir) : List (Option Dir) :=
  let A := some a
  let B := some a.flip
  let N : Option Dir := none
  if a=b then
    if p=A then [A,A,A,A,A,A,A] else if p=B then [A,A,B,A,N,N,N] else [A,A,N,A,N,N,N]
  else
    if p=A then [A,B,A,N,A,N,N] else if p=B then [A,B,B,N,N,B,N] else [A,B,N,N,N,N,N]
theorem exactRow (d : Decomposition P) (i : Nat) (a b : Dir)
    (ho : readOpen d i = some a) (hc : readClose d i = some b) :
    vector d i = row a b (readPrice d i) := by
  cases hp : readPrice d i with
  | none =>
    cases a <;> cases b <;> simp [vector,row,readOpenClose,readClosePrice,readOpenPrice,readAllThree,ho,hc,hp,Dir.flip]
  | some p =>
    cases p <;> cases a <;> cases b <;> simp [vector,row,readOpenClose,readClosePrice,readOpenPrice,readAllThree,ho,hc,hp,Dir.flip]
#print axioms exactRow
end Audit2555.Agreement
