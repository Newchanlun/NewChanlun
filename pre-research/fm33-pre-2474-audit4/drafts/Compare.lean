import ChanExplore.ComboGate
import ChanExplore.ComboVariants
import ChanExplore.Candidates2474
import ChanTest.ClosedFixtures
namespace Audit4
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474 FM33.ComboGate FM33.Combo.Variants FM33.Absorb FM33.Step4
structure Stats where
  total : Nat := 0
  dg : Nat := 0
  dc : Nat := 0
  gc : Nat := 0
  dr : Nat := 0
  gr : Nat := 0
  br : Nat := 0
  b4 : Nat := 0
  b7 : Nat := 0
  b1 : Nat := 0
  b2 : Nat := 0
  open7 : Nat := 0
  deriving Repr, Inhabited
def bad (ps : List (Pen Int)) (rs : List SegRow) (closed : Bool) := rs.countP fun r =>
  r.2.2.isSome == closed && !decide (RawSegValid ps r)
def pref {α} [BEq α] (xs ys : List α) := xs == ys.take xs.length
def record (dir : Dir) (xs : List Int) (s : Stats) : Stats := Id.run do
  let ps := FM33.Eval.fromDir dir xs
  let pp := ps.take (ps.length - 1)
  let d := traceD3 ps 0
  let g := traceGateNext ps 0
  let b := traceGateBoth ps 0
  let c := runC7 ps 0
  let dd := projRows d
  let gg := projRows g
  return ⟨s.total+1, s.dg+(dd != gg).toNat, s.dc+(dd != c).toNat, s.gc+(gg != c).toNat,
    s.dr+(!pref (confirmedRows (traceD3 pp 0)) (confirmedRows d)).toNat,
    s.gr+(!pref (confirmedRows (traceGateNext pp 0)) (confirmedRows g)).toNat,
    s.br+(!pref (confirmedRows (traceGateBoth pp 0)) (confirmedRows b)).toNat,
    s.b4+bad ps (runC4 ps 0) true, s.b7+bad ps c true,
    s.b1+bad ps (projRows (traceD1 ps 0)) true, s.b2+bad ps (projRows (traceD2 ps 0)) true,
    s.open7+bad ps c false⟩
def nextSeed (s : Nat) : Nat := (48271 * s) % 2147483647

def genRandom (seed : Nat) (n : Nat) (maxP : Nat) (firstUp : Bool) : Nat × List Int := Id.run do
  let mut s := nextSeed seed
  let mut x := if firstUp then s % maxP else 1 + (s % maxP)
  let mut rev : List Int := [Int.ofNat x]
  let mut up := firstUp
  for _ in [:n] do
    s := nextSeed s
    let y :=
      if up then
        let span := maxP - x
        x + 1 + (s % span)
      else
        s % x
    x := y
    up := !up
    rev := Int.ofNat x :: rev
  return (s, rev.reverse)
def random (base p n : Nat) : Stats := Id.run do
  let mut s : Stats := {}
  let mut seed := (base + n * 1000003) % 2147483647
  for dir in [Dir.up,.down] do
    for _ in [:4000] do
      let (next,xs) := genRandom seed n p (dir == .up)
      seed := next
      s := record dir xs s
  return s

def showS (label : String) (s : Stats) := IO.println s!"{label} {s.total} {s.dg} {s.dc} {s.gc} {s.dr} {s.gr} {s.br} {s.b4} {s.b7} {s.b1} {s.b2} {s.open7}"

/- 十一笔只计算两种约化确有可能不同的输入。第二次当赢家最早在第九笔确认，再吸两次至少需十三笔。第一赢家至少在第六笔确认，若能再吸两次，其确认笔下标只可能是 5 或 6。首笔约化只动确认笔以前，不动其后原笔。 -/
def containsEnds (a b c d : Int) : Bool := min a b ≤ min c d && max c d ≤ max a b
def possible (vs : Array Int) (j : Nat) : Bool :=
  containsEnds vs[j]! vs[j+1]! vs[j+2]! vs[j+3]! &&
  containsEnds vs[j]! vs[j+3]! vs[j+4]! vs[j+5]!
partial def dfs (p lim fromN : Nat) (dir : Dir) (up : Bool) (depth : Nat) (x : Nat)
    (vs : Array Int) (s : Stats) : Stats := Id.run do
  let mut s := s
  if depth ≥ fromN then
    if p == 5 && lim == 11 then
      if possible vs 5 || possible vs 6 then
        let ps := FM33.Eval.fromDir dir vs.toList
        let d := projRows (traceD3 ps 0)
        let c := runC7 ps 0
        s := { s with total := s.total+1, dc := s.dc + (d != c).toNat }
      else s := { s with total := s.total+1 }
    else s := record dir vs.toList s
  if depth < lim then
    for y in [:p+1] do
      if (if up then x < y else y < x) then
        s := dfs p lim fromN dir (!up) (depth+1) y (vs.push (.ofNat y)) s
  return s
end Audit4
open Chan.Defs.Base Chan.Defs.Alt Audit4
def main (args : List String) : IO Unit := do
  IO.println "组 总数 D3异Next D3异C7 Next异C7 D3改写 Next改写 Both改写 C4坏 C7坏 D1坏 D2坏 C7坏开放"
  match args with
  | ["random"] =>
    for (base,p) in [(20261205,8),(20269999,16)] do
      for n in [12:25] do
        showS s!"P{p}:{n}" (random base p n)
        (← IO.getStdout).flush
  | [pa,li,fr] =>
    let p := pa.toNat!
    for d in [Dir.up,.down] do
      for x in [:p+1] do
        showS s!"{d == Dir.up}:{x}" (dfs p li.toNat! fr.toNat! d (d == .up) 0 x #[.ofNat x] {})
        (← IO.getStdout).flush
  | _ => throw <| IO.userError "参数错误"
