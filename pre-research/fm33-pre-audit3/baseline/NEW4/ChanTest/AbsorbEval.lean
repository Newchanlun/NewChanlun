import ChanExplore.Absorb
import Chan.Defs.Base.Instance
import Mathlib.Algebra.Order.Ring.Rat

namespace FM33.Absorb.Eval
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

def point (q : ℚ) : Bar ℚ := ⟨q, q, le_rfl⟩

def rawBars (vertices : List ℚ) : List (Bar ℚ) :=
  let edges := vertices.zip vertices.tail
  match edges.head?, edges.getLast? with
  | some (a,b), some (y,z) =>
    [point ((a+b)/2)] ++
    edges.flatMap (fun (u,v) => [point u, point ((3*u+v)/4), point ((u+v)/2), point ((u+3*v)/4)]) ++
    [point z, point ((y+z)/2)]
  | _, _ => []

def pensOf (vertices : List ℚ) : List (Pen ℚ) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (rawBars vertices))

def direction (d : Dir) : String := if d = .up then "up" else "down"

def penData (pens : List (Pen ℚ)) : List (String × ℚ × ℚ) :=
  pens.map fun p => (direction p.dir, p.start.pivot.extreme, p.stop.pivot.extreme)

def expectedPens (first : Dir) (vertices : List ℚ) : List (String × ℚ × ℚ) :=
  (vertices.zip vertices.tail).zipIdx.map fun ((a,b),i) =>
    (direction (if i % 2 = 0 then first else first.flip), a, b)

def inputs : List (String × List ℚ) :=
  [("上图",[9,5,8,4,12,5,9,7,11,4,6,1]),
   ("下图",[11,3,6,2,10,3,7,5,9,6,8,1]),
   ("下图改",[11,3,6,2,10,3,7,5,9,4,8,1]),
   ("上图去并列甲",[9,5,8,4,12,6,9,7,11,3,6,1]),
   ("上图去并列乙",[18,10,16,8,24,11,18,14,22,9,12,2])]

#eval inputs.forM fun (name,vs) => do
  let ps := pensOf vs
  let rows := (FM33.Absorb.trace ps 0).map fun (r : Row ℚ) =>
    (r.seg.firstPen,r.endVertex,r.confirmIdx,3+r.seg.more.length)
  IO.println s!"{name} raw={ (rawBars vs).length } pens={ps.length} exact={decide (penData ps = expectedPens .down vs)} rows={repr rows}"

end FM33.Absorb.Eval
