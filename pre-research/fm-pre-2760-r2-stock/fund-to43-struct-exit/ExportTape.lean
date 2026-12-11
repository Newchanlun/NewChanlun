import TO43.Deal
open TO43
def main : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn "n,open,high,low,close,bid,ask,allocated_qty"
  for (b,i) in tape.zipIdx do
    let q := (⟨i+1,b,{}⟩ : Frame).quote
    out.putStrLn s!"{i+1},{b.lo},{b.hi},{b.lo},{b.lo},{q.px},{q.px},{q.depth}"
