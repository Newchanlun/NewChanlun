import ChanExplore.ComboVariants
import ChanExplore.ComboGate
import ChanExplore.Candidates2474
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Combo.Variants (traceD3)
open FM33.Table2474 (SegRow projRows)
open FM33.Step4 (rawSlice)

def fmtK : Option SegTermKind → String
  | none => "O"
  | some .noGap => "N"
  | some .secondFractal => "F"

def fmtRs (rs : List SegRow) : String :=
  "[" ++ String.intercalate ", " (rs.map fun (a, b, k) => s!"({a}->{b} {fmtK k})") ++ "]"

def nextSeed (s : Nat) : Nat := (48271 * s) % 2147483647

/-- 生成随机链，支持偏向小价位（增加平顶与包含频率）。 -/
def genChain (seed n maxP : Nat) (firstUp : Bool) : Nat × List Int := Id.run do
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

/-- 构造偏爱平顶与反复包含的对抗链：上涨时 50% 概率回到历史最大值或次大值。 -/
def genAdversarial (seed n maxP : Nat) (firstUp : Bool) : Nat × List Int := Id.run do
  let mut s := nextSeed seed
  let mut x := if firstUp then s % maxP else 1 + (s % maxP)
  let mut rev : List Int := [Int.ofNat x]
  let mut up := firstUp
  let mut peak := maxP
  for _ in [:n] do
    s := nextSeed s
    let y :=
      if up then
        let span := maxP - x
        if s % 3 == 0 && x < peak then peak
        else x + 1 + ((s / 3) % span)
      else
        if s % 3 == 0 && x > 1 then 1
        else (s / 3) % x
    if up && y > peak then peak := y
    x := y
    up := !up
    rev := Int.ofNat x :: rev
  return (s, rev.reverse)

structure D3Res where
  chains : Nat := 0
  confSegs : Nat := 0
  openSegs : Nat := 0
  confViol : Nat := 0
  openViol : Nat := 0
  c7ConfViol : Nat := 0
  c7OpenViol : Nat := 0
  firstD3 : Option String := none

def testBatch (seedBase count n maxP : Nat) (adv : Bool) : D3Res := Id.run do
  let mut s := seedBase
  let mut r : D3Res := {}
  for i in [:count] do
    let firstUp := i % 2 == 0
    let dir := if firstUp then Dir.up else Dir.down
    let (s', xs) := if adv then genAdversarial s n maxP firstUp else genChain s n maxP firstUp
    s := s'
    let ps := FM33.Eval.fromDir dir xs
    let rowsD3 := projRows (traceD3 ps 0)
    let rowsC7 := projRows (FM33.Combo.traceB81 ps 0)
    r := { r with chains := r.chains + 1 }
    for (a, b, k) in rowsC7 do
      let ok := (segmentOfPens a k (rawSlice ps a b)).isSome
      if !ok then
        if k.isSome then r := { r with c7ConfViol := r.c7ConfViol + 1 }
        else r := { r with c7OpenViol := r.c7OpenViol + 1 }
    for (a, b, k) in rowsD3 do
      let ok := (segmentOfPens a k (rawSlice ps a b)).isSome
      if k.isSome then r := { r with confSegs := r.confSegs + 1 }
      else r := { r with openSegs := r.openSegs + 1 }
      if !ok then
        if k.isSome then r := { r with confViol := r.confViol + 1 }
        else r := { r with openViol := r.openViol + 1 }
        if r.firstD3.isNone then
          r := { r with firstD3 := some s!"dir={if firstUp then "UP" else "DN"} n={n} v={xs} bad=({a}->{b} {fmtK k}) D3={fmtRs rowsD3}" }
  return r

def main : IO Unit := do
  let configs : List (String × Nat × Nat × Nat × Nat × Bool) := [
    ("std_P5_n16", 101, 20000, 16, 5, false),
    ("std_P5_n22", 202, 20000, 22, 5, false),
    ("std_P5_n28", 303, 15000, 28, 5, false),
    ("std_P7_n24", 404, 20000, 24, 7, false),
    ("adv_P6_n20", 505, 20000, 20, 6, true),
    ("adv_P6_n28", 606, 15000, 28, 6, true),
    ("adv_P10_n26", 707, 15000, 26, 10, true)
  ]
  let tasks := configs.map fun (lbl, sd, cnt, n, mp, adv) =>
    Task.spawn (prio := .dedicated) fun () => (lbl, testBatch sd cnt n mp adv)
  for t in tasks do
    let (lbl, r) := t.get
    IO.println s!"[{lbl}] chains={r.chains} D3_conf={r.confViol}/{r.confSegs} D3_open={r.openViol}/{r.openSegs} (C7_conf={r.c7ConfViol}, C7_open={r.c7OpenViol})"
    if let some w := r.firstD3 then
      IO.println s!"  !!! D3 VIOLATION: {w}"
