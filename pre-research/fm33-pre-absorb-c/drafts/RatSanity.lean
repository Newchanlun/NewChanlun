import ChanTest.AbsorbBEval
import ChanTest.AbsorbRegression
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Absorb FM33.Absorb.B FM33.Absorb.Eval FM33.Absorb.Regression

#eval do
  let a5q := pensOf [0,6,2,10,4,10,6,8,5,7,3]
  IO.println s!"a5Real (Rat) pens={a5q.length} winInfo={repr (winInfo a5q)}"
  let u79q := pensOf [9,5,8,4,12,5,9,7,11,4,6,1]
  match u79q.drop 3 with
  | f :: xs =>
    let hit := fracIdx .down f.start.pivot.extreme f.stop.pivot.extreme 1 xs
    let red := (reduce .down f xs).map fun (c : Cut ℚ) => (c.extra, c.head.start.pivot.extreme, c.head.stop.pivot.extreme)
    let nt4 := (xs.take 4).all fun p => decide (p.dir = Dir.down) || decide (p.start.pivot.extreme ≠ f.start.pivot.extreme)
    let ntAll := xs.all fun p => decide (p.dir = Dir.down) || decide (p.start.pivot.extreme ≠ f.start.pivot.extreme)
    IO.println s!"upper79 (Rat) drop3 hit={repr hit} reduce={repr red} noTie4={nt4} noTieAll={ntAll}"
  | [] => IO.println "unexpected empty"
