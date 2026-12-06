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
#eval ("81_2a", showRows (rows [0, 3, 1, 8, 5, 7, 3, 7, 5, 9]), rows [0, 3, 1, 8, 5, 7, 3, 7, 5, 9] == [(0, 9, none)])
#eval ("81_2b", showRows (rows [0, 3, 1, 8, 5, 7, 3, 7, 5, 8]), rows [0, 3, 1, 8, 5, 7, 3, 7, 5, 8] == [(0, 9, none)])
#eval ("81_2c", showRows (rows [0, 3, 1, 9, 5, 7, 3, 7, 5, 8]), rows [0, 3, 1, 9, 5, 7, 3, 7, 5, 8] == [(0, 9, none)])
#eval ("81_2d", showRows (rows [0, 3, 1, 8, 5, 6, 3, 7, 5, 9]), rows [0, 3, 1, 8, 5, 6, 3, 7, 5, 9] == [(0, 9, none)])
#eval ("81_2e", showRows (rows [0, 3, 1, 8, 5, 6, 3, 7, 5, 8]), rows [0, 3, 1, 8, 5, 6, 3, 7, 5, 8] == [(0, 9, none)])
#eval ("81_2f", showRows (rows [0, 3, 1, 9, 5, 6, 3, 7, 5, 8]), rows [0, 3, 1, 9, 5, 6, 3, 7, 5, 8] == [(0, 9, none)])
#eval ("81_2g", showRows (rows [0, 3, 1, 8, 5, 7, 3, 6, 5, 9]), rows [0, 3, 1, 8, 5, 7, 3, 6, 5, 9] == [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)])
#eval ("81_2h", showRows (rows [0, 3, 1, 8, 5, 7, 3, 6, 5, 8]), rows [0, 3, 1, 8, 5, 7, 3, 6, 5, 8] == [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)])
#eval ("81_2i", showRows (rows [0, 3, 1, 9, 5, 7, 3, 6, 5, 8]), rows [0, 3, 1, 9, 5, 7, 3, 6, 5, 8] == [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)])
#eval ("79_upper", showRows (rows [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1]), rows [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1] == [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)])
#eval ("79_lower", showRows (rows [11, 3, 6, 2, 10, 3, 7, 5, 9, 6, 8, 1]), rows [11, 3, 6, 2, 10, 3, 7, 5, 9, 6, 8, 1] == [(0, 3, some .noGap), (3, 10, none)])
#eval ("79_lower_mod", showRows (rows [11, 3, 6, 2, 10, 3, 7, 5, 9, 4, 8, 1]), rows [11, 3, 6, 2, 10, 3, 7, 5, 9, 4, 8, 1] == [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)])
#eval ("79_upper_nt1", showRows (rows [9, 5, 8, 4, 12, 6, 9, 7, 11, 3, 6, 1]), rows [9, 5, 8, 4, 12, 6, 9, 7, 11, 3, 6, 1] == [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)])
#eval ("79_upper_nt2", showRows (rows [18, 10, 16, 8, 24, 11, 18, 14, 22, 9, 12, 2]), rows [18, 10, 16, 8, 24, 11, 18, 14, 22, 9, 12, 2] == [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)])
#eval ("81_1a", showRows (rows [0, 3, 1, 9, 6, 8, 5, 8, 6, 10]), rows [0, 3, 1, 9, 6, 8, 5, 8, 6, 10] == [(0, 9, none)])
#eval ("81_1b", showRows (rows [0, 3, 1, 9, 6, 8, 5, 8, 6, 9]), rows [0, 3, 1, 9, 6, 8, 5, 8, 6, 9] == [(0, 9, none)])
#eval ("81_1c", showRows (rows [0, 3, 1, 10, 6, 8, 5, 8, 6, 9]), rows [0, 3, 1, 10, 6, 8, 5, 8, 6, 9] == [(0, 9, none)])
#eval ("81_1d", showRows (rows [0, 3, 1, 9, 6, 7, 5, 8, 6, 10]), rows [0, 3, 1, 9, 6, 7, 5, 8, 6, 10] == [(0, 9, none)])
#eval ("81_1e", showRows (rows [0, 3, 1, 9, 6, 7, 5, 8, 6, 9]), rows [0, 3, 1, 9, 6, 7, 5, 8, 6, 9] == [(0, 9, none)])
#eval ("81_1f", showRows (rows [0, 3, 1, 10, 6, 7, 5, 8, 6, 9]), rows [0, 3, 1, 10, 6, 7, 5, 8, 6, 9] == [(0, 9, none)])
#eval ("81_1g", showRows (rows [0, 3, 1, 9, 6, 8, 5, 7, 6, 10]), rows [0, 3, 1, 9, 6, 8, 5, 7, 6, 10] == [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)])
#eval ("81_1h", showRows (rows [0, 3, 1, 9, 6, 8, 5, 7, 6, 9]), rows [0, 3, 1, 9, 6, 8, 5, 7, 6, 9] == [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)])
#eval ("81_1i", showRows (rows [0, 3, 1, 10, 6, 8, 5, 7, 6, 9]), rows [0, 3, 1, 10, 6, 8, 5, 7, 6, 9] == [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)])
#eval ("78_52", showRows (rows [0, 2, 1, 7, 5, 6, 3, 7, 5, 8]), rows [0, 2, 1, 7, 5, 6, 3, 7, 5, 8] == [(0, 9, none)])
#eval ("67_28_up", showRows (rows [2, 7, 5, 9, 6, 8, 1]), rows [2, 7, 5, 9, 6, 8, 1] == [(0, 3, some .noGap), (3, 6, none)])
#eval ("67_28_down", showRows (rows [8, 3, 5, 1, 4, 2, 9]), rows [8, 3, 5, 1, 4, 2, 9] == [(0, 3, some .noGap), (3, 6, none)])
end AuditGrid
