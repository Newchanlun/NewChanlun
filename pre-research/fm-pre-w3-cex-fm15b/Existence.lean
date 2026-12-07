import AuditBase
open Chan.Defs.Order Chan.Defs.Alt FM
def countWitness (k : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let us := segs k .up true
  let ds := segs k .down true
  let mut total := 0
  let mut weak := 0
  let mut realTurn := 0
  let mut fixed := 0
  let mut outside := 0
  for a in us do
    for b in ds do
      for c in us do
        total := total + 1
        let inter := decide (overlapsList a.range [b.range,c.range])
        let old := decide (a.range.lo ≤ c.range.hi) && !inter
        if old then weak := weak + 1
        let joinedTurns := decide (a.exit = b.entry ∧ b.exit = c.entry ∧
          a.entry < a.exit ∧ b.exit < b.entry ∧ c.entry < c.exit)
        if old && joinedTurns then realTurn := realTurn + 1
        if joinedTurns && inter && decide (c.exit < a.entry ∧ a.range.lo < a.entry ∧ a.entry < a.range.hi)
          then
            fixed := fixed + 1
            if a.zigEnd ≠ b.zigStart ∨ b.zigEnd ≠ c.zigStart then outside := outside + 1
  return (total,weak,realTurn,fixed,outside)
#eval do
  for k in [1,2,3,4,5] do
    let (n,w,r,f,o) := countWitness k
    IO.println s!"存在 {k} {n} {w} {r} {f} {o}"

