import Chan.Defs.Base.Segment
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
namespace Seam2474
def rawBarsInt (vertices : List Int) : List (Bar Int) :=
  let edges := vertices.zip vertices.tail
  match edges.head?, edges.getLast? with
  | some (a, b), some (y, z) =>
    let pt (x : Int) : Bar Int := ⟨x, x, le_rfl⟩
    [pt (2 * a + 2 * b)] ++
    edges.flatMap (fun (u, v) =>
      [pt (4 * u), pt (3 * u + v), pt (2 * u + 2 * v), pt (u + 3 * v)]) ++
    [pt (4 * z), pt (2 * y + 2 * z)]
  | _, _ => []

def pensOfInt (vertices : List Int) : List (Pen Int) :=
  parsePens oldPenRule (klineNormalize ⟨.up⟩ (rawBarsInt vertices))


def moveHead (p : Pen Int) : Pen Int :=
  let a := { p.start.pivot with first := p.start.pivot.first + 1 }
  if h : a.kind ≠ p.stop.pivot.kind ∧ a.first + 3 ≤ p.stop.pivot.first then
    ⟨⟨a,none,by simp⟩, ⟨p.stop.pivot,some a,by simpa using h⟩,rfl⟩
  else p

def vs : List Int := [9,5,8,4,12,5,9,7,11,4,6,1]
def ps : List (Pen Int) := (pensOfInt vs).modify 4 moveHead
def rows := segmentTrace .main ps 0
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
example : rows.map (·.firstPen) = [0,8] ∧ rows.map (fun s => s.a.dir) = [.down,.down] := by decide +kernel
example : (rows.map (fun s => (s.firstPen,s.firstPen+3+s.more.length))) = [(0,3),(8,11)] := by decide +kernel
example : ¬ ps.IsChain (fun x y => x.stop.pivot = y.start.pivot) := by decide +kernel
example : (parseSegments .main ps 0).items.map Seg.dir = [.down,.up] := by decide +kernel
#eval rows.map fun s => (s.firstPen,s.firstPen + 3 + s.more.length,s.a.dir == .up)
end Seam2474
