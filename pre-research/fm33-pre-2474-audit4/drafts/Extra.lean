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
  let c := runC7 ps 0
  let c4 := runC4 ps 0
  let d1 := projRows (traceD1 ps 0)
  let d2 := projRows (traceD2 ps 0)
  let d := traceD3 ps 0
  let dpre := traceD3 (ps.take (ps.length - 1)) 0
  return ⟨s.total+1, s.dg+bad ps c4 false, s.dc+bad ps d1 false, s.gc+bad ps d2 false,
    s.dr+(!pref (confirmedRows dpre) (confirmedRows d)).toNat, 0, 0,
    s.b4+bad ps c4 true, s.b7+bad ps c true, s.b1+bad ps d1 true,
    s.b2+bad ps d2 true, s.open7+bad ps c false⟩
def showS (label : String) (s : Stats) := IO.println s!"{label} {s.total} {s.dg} {s.dc} {s.gc} {s.dr} {s.gr} {s.br} {s.b4} {s.b7} {s.b1} {s.b2} {s.open7}"

partial def dfs (p lim fromN : Nat) (dir : Dir) (up : Bool) (depth : Nat) (x : Nat)
    (vs : Array Int) (s : Stats) : Stats := Id.run do
  let mut s := s
  if depth ≥ fromN then
    s := record dir vs.toList s
  if depth < lim then
    for y in [:p+1] do
      if (if up then x < y else y < x) then
        s := dfs p lim fromN dir (!up) (depth+1) y (vs.push (.ofNat y)) s
  return s
end Audit4
open Chan.Defs.Base Chan.Defs.Alt Audit4
def main (args : List String) : IO Unit := do
  IO.println "组 总数 C4坏开放 D1坏开放 D2坏开放 D3改写 未用 未用 C4坏确认 C7坏确认 D1坏确认 D2坏确认 C7坏开放"
  match args with
  | ["part", direction, xi] =>
    let d := if direction == "up" then Dir.up else Dir.down
    let x := xi.toNat!
    showS s!"{d == .up}:{x}" (dfs 3 15 12 d (d == .up) 0 x #[.ofNat x] {})
  | [pa,li,fr] =>
    let p := pa.toNat!
    for d in [Dir.up,.down] do
      for x in [:p+1] do
        showS s!"{d == Dir.up}:{x}" (dfs p li.toNat! fr.toNat! d (d == .up) 0 x #[.ofNat x] {})
        (← IO.getStdout).flush
  | _ => throw <| IO.userError "参数错误"
