import ChanExplore.ComboGate
import ChanTest.Table2474Input
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Table2474
open FM33.Combo (traceB81)
open FM33.Combo.Variants (traceD1 traceD2 traceD3)
open FM33.ComboGate (traceGateNext traceGateBoth traceGateCur runGateNext runGateBoth runGateCur)
open FM33.Step4 (rawSlice)

def fmtK : Option SegTermKind → String
  | none => "O"
  | some .noGap => "N"
  | some .secondFractal => "F"

def fmtRows (rs : List SegRow) : String :=
  "[" ++ String.intercalate ", " (rs.map fun (a, b, k) => s!"({a}→{b} {fmtK k})") ++ "]"

def check26 : IO Unit := do
  IO.println "=== 26 CASES: Combo7 vs GateNext vs GateBoth vs GateCur ==="
  let mut diffNext := 0
  let mut diffBoth := 0
  let mut diffCur := 0
  for (name, _, vs, exp) in allCases do
    let ps := pensOfRat (toRatList vs)
    let r7 := runC7 ps 0
    let rn := runGateNext ps 0
    let rb := runGateBoth ps 0
    let rc := runGateCur ps 0
    if rn != r7 then
      diffNext := diffNext + 1
      IO.println s!"  DIFF GateNext {name}: C7={fmtRows r7} Next={fmtRows rn} exp={fmtRows exp}"
    if rb != r7 then
      diffBoth := diffBoth + 1
      IO.println s!"  DIFF GateBoth {name}: C7={fmtRows r7} Both={fmtRows rb} exp={fmtRows exp}"
    if rc != r7 then
      diffCur := diffCur + 1
      IO.println s!"  DIFF GateCur  {name}: C7={fmtRows r7} Cur={fmtRows rc} exp={fmtRows exp}"
  IO.println s!"Diff counts vs C7: GateNext={diffNext}, GateBoth={diffBoth}, GateCur={diffCur}"

def vv16 : List Int := [0,10,2,16,8,16,4,12,0,2,1,10,6,14,5,10,3]

def check16 : IO Unit := do
  let ps := pensOfRat (toRatList vv16)
  IO.println "\n=== 16-PEN AUDIT WITNESS ==="
  IO.println s!"C1       = {fmtRows (runC1 ps 0)}"
  IO.println s!"C8b      = {fmtRows (runC8b ps 0)}"
  IO.println s!"C3(M4a)  = {fmtRows (runC3 ps 0)}"
  IO.println s!"C4(M4b)  = {fmtRows (runC4 ps 0)}"
  IO.println s!"C7(Combo)= {fmtRows (runC7 ps 0)}"
  IO.println s!"D1       = {fmtRows (projRows (traceD1 ps 0))}"
  IO.println s!"D2       = {fmtRows (projRows (traceD2 ps 0))}"
  IO.println s!"D3       = {fmtRows (projRows (traceD3 ps 0))}"
  IO.println s!"GateNext = {fmtRows (runGateNext ps 0)}"
  IO.println s!"GateBoth = {fmtRows (runGateBoth ps 0)}"
  IO.println s!"GateCur  = {fmtRows (runGateCur ps 0)}"
  IO.println "\n--- Prefix trace on 16-pen witness (k = 6..16) ---"
  for k in [6 : 17] do
    let sub := ps.take k
    IO.println s!"k={k}: C7={fmtRows (runC7 sub 0)} | Next={fmtRows (runGateNext sub 0)} | Both={fmtRows (runGateBoth sub 0)} | Cur={fmtRows (runGateCur sub 0)}"

def main : IO Unit := do
  check26
  check16
