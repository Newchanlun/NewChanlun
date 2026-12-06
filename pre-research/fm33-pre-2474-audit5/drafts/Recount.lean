import ChanExplore.SegMin
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474 (runC1)
open FM33.SegMin (runSegMin)

def countOne (d : Dir) (xs : List Int) (checkRw : Bool) : Nat × Nat := Id.run do
  let ps := FM33.Eval.fromDir d xs
  let old := runC1 ps 0
  let delta := decide (runSegMin ps 0 ≠ old)
  if !checkRw then return (delta.toNat,0)
  let closed := fun rs : List FM33.Table2474.SegRow => rs.filter (fun r => r.2.2.isSome)
  let pre := closed (runC1 ps.dropLast 0)
  return (delta.toNat, (decide (pre ≠ (closed old).take pre.length)).toNat)

def randBatch (p n : Nat) : Nat × Nat := Id.run do
  let mut seed := ((if p == 8 then 20261205 else 20269999) + n * 1000003) % 2147483647
  let step := fun s => (48271 * s) % 2147483647
  let mut result := (0,0)
  for d in [Dir.up, .down] do
    for _ in [:4000] do
      seed := step seed
      let mut up := d == Dir.up
      let mut x := (if up then 0 else 1) + seed % p
      let mut vs := [Int.ofNat x]
      for _ in [:n] do
        seed := step seed
        x := if up then x+1 + seed % (p-x) else seed % x
        vs := (Int.ofNat x)::vs
        up := !up
      let (delta,rw) := countOne d vs.reverse true
      result := (result.1 + delta,result.2 + rw)
  return result

def tree (d : Dir) (up : Bool) (x : Nat) (rev : List Int) (depth : Nat) : Nat → Nat × Nat
  | 0 => (1, (countOne d rev.reverse false).1)
  | k+1 => Id.run do
    let mut r := (1, if depth < 6 then 0 else (countOne d rev.reverse false).1)
    for y in [:6] do
      if (if up then x < y else y < x) then
        let t := tree d (!up) y (Int.ofNat y::rev) (depth+1) k
        r := (r.1+t.1, r.2+t.2)
    return r

def main (args : List String) : IO Unit := do
  match args with
  | ["random", p, n] => IO.println s!"随机 {p} {n} {randBatch p.toNat! n.toNat!}"
  | ["short", x, y, z] =>
    let (x,y,z) := (x.toNat!, y.toNat!, z.toNat!)
    let up := x < y
    IO.println s!"全量分片 {x} {y} {z} {tree (if up then Dir.up else .down) up z [Int.ofNat z,Int.ofNat y, Int.ofNat x] 2 9}"
  | _ => throw (IO.userError "参数错误")
