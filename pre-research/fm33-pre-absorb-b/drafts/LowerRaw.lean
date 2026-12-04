import ChanTest.AbsorbBEval
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33.Absorb FM33.Absorb.B FM33.Absorb.Eval

def actualEdges (src ps : List (Pen ℚ)) : Option (List (Nat × Nat)) := do
  let w ← winner 0 0 ps
  let (qs,_) := reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size+1))
  qs.mapM fun q => do
    let a ← src.findIdx? (fun (p : Pen ℚ) => decide (p.start.pivot = q.start.pivot))
    let b ← src.findIdx? (fun (p : Pen ℚ) => decide (p.stop.pivot = q.stop.pivot))
    return (a,b+1)

#eval do
  let vs : List ℚ := [11,3,6,2,10,3,7,5,9,6,8,1]
  let src := pensOf vs
  for k in [9,10,11] do
    IO.println s!"下图 原笔前缀 {k}: {repr (actualEdges src (src.take k))}"
  let lastPrice := ((traceB src 0)[1]?).bind fun (r : Row ℚ) =>
    ((r.seg.c::r.seg.more).getLast?).map fun (p : Pen ℚ) => (r.seg.firstPen,r.endVertex,p.stop.pivot.extreme)
  IO.println s!"实际第二段（起点、终点、止价）={repr lastPrice}; 原顶点8价={repr ((src[7]?).map fun (p : Pen ℚ) => p.stop.pivot.extreme)}"
