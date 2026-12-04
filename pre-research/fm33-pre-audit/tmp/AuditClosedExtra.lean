import ChanTest.ClosedFixtures
import ChanExplore.RawMain
open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base FM33 FM33.Eval

def inspectPens (label : String) (xs : List Int) : IO Unit := do
  let ps := pens xs
  let dirStr := fun (d : Dir) => if d == .up then "up" else "down"
  let summary := ps.map fun p => (dirStr p.dir, p.start.pivot.extreme, p.stop.pivot.extreme, p.range.lo, p.range.hi)
  IO.println s!"[AUDIT-CLOSED {label}] loyal={loyal xs ps} len={ps.length} pens={repr summary}"

def main : IO Unit := do
  inspectPens "tied [0,2,1,2,0]" [0,2,1,2,0]
  inspectPens "inner [3,0,2,1,2,0]" [3,0,2,1,2,0]
  inspectPens "short" [4,5,4,6,1,4,3,5,2,5,1,5,0]
  inspectPens "laterPrices" laterPrices
  -- Also test raw_T2_failure's pen list
  let raw := fromDir .up [0,3,1,4,2,4,0,1,2]
  let dirStr := fun (d : Dir) => if d == .up then "up" else "down"
  IO.println s!"[AUDIT-RAW-T2] loyal={loyal [0,3,1,4,2,4,0,1,2] raw} lastPen={repr (raw.getLast?.map fun p => (dirStr p.dir, p.start.pivot.extreme, p.stop.pivot.extreme, p.range.lo, p.range.hi))}"
