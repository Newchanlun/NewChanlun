import AuditBase
open Chan.Defs.Order Chan.Defs.Alt FM

-- 在每个方向与值域的纤维内逐个核对原记录的几何投影。权重从真段计数，不取猜测的乘数。
def geomFibers : List (Seg (Fin 4) × Nat × Bool) := do
  let d ← dirs
  let s ← segs 4 d false
  let fiber := (segs 4 d true).filter fun u => u.range == s.range
  return (s,fiber.length,fiber.all fun u =>
    u.dir == s.dir && u.range == s.range && u.zigStart == s.zigStart && u.zigEnd == s.zigEnd)

def weighted (n : Nat) : Nat × Nat × Nat × Nat := Id.run do
  let mut count := 0
  let mut zcount := 0
  let mut windows := 0
  let mut zcases := 0
  let fs := geomFibers
  for s in alts (fun d => segs 4 d false) n do
    let mut w := 1
    for x in s.items do
      w := w * ((fs.find? (fun row => row.1 == x)).map (·.2.1)).getD 0
    count := count + w
    if joined s.items then
      zcases := zcases + 1
      zcount := zcount + w
      windows := windows + w*(n-2)
  return (count,zcount,windows,zcases)
#eval do
  if !geomFibers.all (·.2.2) then throw (IO.userError "几何投影不一致")
  for n in [:5] do IO.println s!"纤维 {n} {repr (weighted n)}"

