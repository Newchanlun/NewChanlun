import Chan.Defs.Base.Segment
import Mathlib.Algebra.Order.Ring.Rat
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
namespace AuditGrid
def rawBarsRat (vertices : List ℚ) : List (Bar ℚ) :=
  let edges := vertices.zip vertices.tail
  match edges.head?, edges.getLast? with
  | some (a, b), some (y, z) =>
    let pt (q : ℚ) : Bar ℚ := ⟨q, q, le_rfl⟩
    [pt ((a + b) / 2)] ++
    edges.flatMap (fun (u, v) =>
      [pt u, pt ((3 * u + v) / 4), pt ((u + v) / 2), pt ((u + 3 * v) / 4)]) ++
    [pt z, pt ((y + z) / 2)]
  | _, _ => []

def pensOfRat (vertices : List ℚ) : List (Pen ℚ) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (rawBarsRat vertices))

def rows (vs : List ℚ) := (segmentTrace .main (pensOfRat vs) 0).map fun s => (s.firstPen,s.firstPen+3+s.more.length,s.endedBy)
def showRows (xs : List (Nat × Nat × Option SegTermKind)) := xs.map fun (a,b,k) => (a,b,match k with | none => 0 | some .noGap => 1 | some .secondFractal => 2)
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

def chain := pensOfRat [0,1,0,2,1,2,0,1,0]
def key (n : Nat) := (atTimeMain (chain.take n)).map fun w => (w.1,w.2.2.1)
example : key 6 = some (3,2) ∧ key 8 = some (3,4) := by decide +kernel
end AuditGrid
