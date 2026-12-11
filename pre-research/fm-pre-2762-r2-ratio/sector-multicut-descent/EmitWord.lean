import Market
open Multi QCert
def main : IO Unit := do
  let l := word (tape (1/2))
  for (q,b) in l do
    let side := if q.side == .lo then "lo" else "hi"
    let op := if q.op == .lt then "lt" else "le"
    IO.println s!"{side}\t{op}\t{q.lhs.val}\t{q.rhs.val}\t{b}"
