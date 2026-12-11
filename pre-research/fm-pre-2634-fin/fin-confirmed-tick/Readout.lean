import Accounts
open ConfirmedTick ConfirmedTick.Accounts Chan.Defs.Dynamics SessionRead SessionResult

#eval IO.println s!"down: {repr (bill densePrices .down)}"
#eval IO.println s!"up:   {repr (bill mirror .up)}"
#eval do
  for m in ([17,18] : List NewClockTree.Time) do
    let h := timed m
    IO.println s!"T={m.val} pivots={repr ((FinClockFrame.pivots h).map Chan.Defs.Base.LocalFractal.extremeAt)}"
    IO.println s!"  tick canonical/confirmed frame: {(FinClockFrame.frame? h).isSome} / {(ConfirmedTick.frame? h).isSome}"
    IO.println s!"  daily canonical: {repr (trace standard h .canonical)}"
    IO.println s!"  daily confirmed: {repr (trace standard h .confirmed)}"
    IO.println s!"  daily confirmed force, labels: {repr (force h)}, {repr (label h)}"
