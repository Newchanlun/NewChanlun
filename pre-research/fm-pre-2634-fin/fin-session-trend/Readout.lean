import BaseRead
open SessionResult SessionRead NewClockTree
def one (m : Time) := do
  let h := timed m
  IO.println s!"T={m} reported={repr h}"
  IO.println s!"  confirmed: {repr (trace standard h .confirmed)}"
  IO.println s!"  canonical(default): {repr (trace standard h .canonical)}"
  IO.println s!"  canonical(entry): {repr (trace entry h .canonical)}"
  IO.println s!"  force,new low={repr (force h)}, trend/consol/online={repr (label h)}"
  IO.println s!"  empty/up/down confirm,touch={repr (follow h [],follow h [quote (call width m 16 18)],follow h [quote (call width m 16 15)])}"
  IO.println s!"  frozen raw-clock pivots={repr ((FinClockFrame.pivots h).map Chan.Defs.Base.LocalFractal.extremeAt)}, builds frame={repr (FinClockFrame.frame? h).isSome}"
#eval one 17
#eval one 18
