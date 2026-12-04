module

public import Chan.Defs.Base.Instance
meta import Chan.Defs.Base.Instance
public import Mathlib.Algebra.Order.Ring.Rat
meta import Mathlib.Algebra.Order.Ring.Rat

@[expose] public section

namespace Pre079

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base

def point (q : ℚ) : Bar ℚ := ⟨q, q, le_rfl⟩

def rawBars (vertices : List ℚ) : List (Bar ℚ) :=
  let edges := vertices.zip vertices.tail
  match edges.head?, edges.getLast? with
  | some (a,b), some (y,z) =>
    [point ((a+b)/2)] ++
    edges.flatMap (fun (u,v) => [point u, point ((3*u+v)/4), point ((u+v)/2), point ((u+3*v)/4)]) ++
    [point z, point ((y+z)/2)]
  | _, _ => []

def cases : List (String × Dir × List ℚ) :=
  [("上图", .down, [9,5,8,4,12,5,9,7,11,4,6,1]),
   ("下图", .down, [11,3,6,2,10,3,7,5,9,6,8,1]),
   ("下图改", .down, [11,3,6,2,10,3,7,5,9,4,8,1]),
   ("上图去并列 A", .down, [9,5,8,4,12,6,9,7,11,3,6,1]),
   ("上图去并列 B（×2）", .down, [18,10,16,8,24,12,18,14,22,9,12,2]),
   ("W", .up, [0,12,8,40,30,36,26,34,28,44,35,42,32,50])]

def pensOf (vertices : List ℚ) : List (Pen ℚ) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (rawBars vertices))

def direction (d : Dir) : String := if d = .up then "up" else "down"

def penData (pens : List (Pen ℚ)) : List (String × ℚ × ℚ) :=
  pens.map fun p => (direction p.dir, p.start.pivot.extreme, p.stop.pivot.extreme)

def expectedPens (first : Dir) (vertices : List ℚ) : List (String × ℚ × ℚ) :=
  (vertices.zip vertices.tail).zipIdx.map fun ((a,b),i) =>
    (direction (if i % 2 = 0 then first else first.flip), a, b)

def showInput (label : String) (first : Dir) (vertices : List ℚ) : IO Unit := do
  let raw := rawBars vertices
  let merged := klineNormalize ⟨.up⟩ raw
  let pens := pensOf vertices
  IO.println s!"[{label}] 原始 K 线 {raw.length} 根（逐根 [lo,hi]）: {raw.map fun b => [b.lo,b.hi]}"
  IO.println s!"[{label}] 标准 K 线 {merged.length} 根；局部分型 {((scanLocalFractals merged).map (·.extreme))}"
  IO.println s!"[{label}] 解析笔 {pens.length} 根（方向、起端、末端）: {repr (penData pens)}"
  IO.println s!"[{label}] 笔数、方向及双端点逐项一致: {decide (penData pens = expectedPens first vertices)}"

#eval cases.forM fun (label,first,vertices) => showInput label first vertices

end Pre079
