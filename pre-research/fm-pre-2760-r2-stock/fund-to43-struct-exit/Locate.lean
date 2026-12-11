import TO43.Read
open TO43 R2.TopCase
def main : IO Unit := do
  let mut s := Engine.init
  let mut cache : Option Cache := none
  let mut entered := false
  let mut touched := false
  let mut gg : Int := 0
  let mut prev : Int := 0
  for (bar,i) in tape.zipIdx do
    s := Engine.step s bar
    let c := cachedAt s cache
    cache := some c
    let r := c.reading
    if !entered && r.buyKey.isSome then
      if let some b := r.buyKey then
        gg := b.gg; entered := true
        IO.println s!"BUY {i+1} @ {bar.lo} gg={gg} key={repr b}"; (← IO.getStdout).flush
    else if entered then
      if !touched && bar.lo ≤ gg then
        touched := true
        IO.println s!"TOUCH {i+1} @ {bar.lo} prev={prev} sell?={r.sellKey.isSome}"; (← IO.getStdout).flush
      if let some e := r.sellKey then
        IO.println s!"SELL {i+1} @ {bar.lo} key={repr e}"; return
    prev := bar.lo
    if (i+1)%500 == 0 then IO.println s!"{i+1}"; (← IO.getStdout).flush
