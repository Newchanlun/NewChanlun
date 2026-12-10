import Decimal
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
namespace R2.CanonDeep

def rawRows : Nat→Nat→List (List Nat)
  | 0,_=>[]
  | d+1,h=>marks (count d) (9*h) :: rawRows d (9*h)
def localRows : Nat→Nat→List (Stage ℚ × List Nat)
  | 0,_=>[]
  | d+1,h=>(st (word (d+1)) (count (d+1)) h,marks (count d) 9) :: localRows d (9*h)

/-- 不只检查每层 exists：整份原始切点送入主线 realize，返回每一行的局部切点和同一个顶段。 -/
theorem realizedAllDepth (d h:Nat) (hh:0<h) :
    (rawRows d h).length=d ∧
    realize .firstSegment (st (word d) (count d) h) (rawRows d h) =
       some (localRows d h,st (word 0) 1 (9^d*h)) := by
  induction d generalizing h with
  | zero=>simp [rawRows,localRows,count,realize]
  | succ d ih=>
    have hx:=ih (9*h) (by omega)
    refine ⟨by simp [rawRows,hx.1],?_⟩
    simp only [rawRows,localRows,realize,word,count,ascendRow _ (countPos d) hh (wordStrict d)]
    change (do let (hist,top) ← realize .firstSegment (st (word d) (count d) (9*h)) (rawRows d (9*h))
               pure ((st (fine (word d)) (9*count d) h,marks (count d) 9)::hist,top)) = _
    rw [hx.2,pow_succ,Nat.mul_assoc]
    rfl
#print axioms realizedAllDepth
#print axioms arbitraryFiniteDepth
#print axioms decimalRestores
end R2.CanonDeep
