import ChanExplore.ComboGate
import ChanTest.Table2474Input

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Absorb (Row Win sizes cutAt openRow)
open FM33.Absorb.B (reduceB shift rowAt)
open FM33.Combo (breakPure81 atTime81 winner81 traceB81)
open FM33.ComboGate (rawStartValid rawSliceValid gateNext gateBoth gateCur atTimeGate winnerGate traceGateNext traceGateBoth traceGateCur)
open FM33.Table2474 (SegRow projRows pensOfRat toRatList)
open FM33.Step4 (rawSlice)

def vv16 : List Int := [0,10,2,16,8,16,4,12,0,2,1,10,6,14,5,10,3]

def fmtK : Option SegTermKind → String
  | none => "O"
  | some .noGap => "N"
  | some .secondFractal => "F"

def fmtPen (p : Pen ℚ) : String :=
  let d := if p.dir = .up then "↑" else "↓"
  s!"{d}({p.start.pivot.extreme}->{p.stop.pivot.extreme},[{p.range.lo},{p.range.hi}])"

def fmtPensWithPos (pos : Nat → Nat) (ps : List (Pen ℚ)) : String :=
  String.intercalate ", " (ps.zipIdx.map fun (p, i) =>
    s!"w{i}[orig {pos i}→{pos (i+1)}]:{fmtPen p}")

def dumpSteps (name : String) (g : FM33.ComboGate.RawGate ℚ) (origPens : List (Pen ℚ)) : IO Unit := do
  IO.println s!"\n================ {name} ================"
  let mut pos : Nat → Nat := (0 + ·)
  let mut ps := origPens
  let mut segIdx := 1
  for _ in [:origPens.length + 1] do
    IO.println s!"[第 {segIdx} 段起于 orig {pos 0}, 工作笔长={ps.length}]"
    IO.println s!"  工作笔列: {fmtPensWithPos pos ps}"
    match winnerGate g origPens pos ps with
    | none =>
      match openRow 0 0 ps with
      | none => IO.println "  无确认，无开放尾段，结束。"
      | some o =>
        let r := rowAt pos o
        let sl := rawSlice origPens r.seg.firstPen r.endVertex
        let ok := (segmentOfPens r.seg.firstPen r.seg.endedBy sl).isSome
        IO.println s!"  无确认，输出开放尾段 ({r.seg.firstPen}→{r.endVertex} O), 工作笔数={o.endVertex}, 原笔数={r.endVertex - r.seg.firstPen}, segmentOfPens={ok}"
      break
    | some w =>
      let r := rowAt pos w.row
      let k := w.row.confirmIdx.getD 0
      let tWork := w.size + 1 + k
      let confirmOrig := pos tWork
      let (qs, h) := reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      let sl := rawSlice origPens r.seg.firstPen r.endVertex
      let okCur := (segmentOfPens r.seg.firstPen r.seg.endedBy sl).isSome
      let okNext := rawStartValid origPens r.endVertex
      IO.println s!"  确认段 ({r.seg.firstPen}→{r.endVertex} {fmtK r.seg.endedBy}): 工作切点 n={w.size}, 确认偏置 k={k}, 确认时刻工作长 t={tWork} (原顶点 {confirmOrig})"
      IO.println s!"    本段原切片过 segmentOfPens={okCur}, 下段起点 {r.endVertex} 原前三笔有交={okNext}"
      IO.println s!"    首笔并入 cut.extra={w.cut.extra}, cut.head={fmtPen w.cut.head}"
      IO.println s!"    确认笔并入 sweep 删笔数 h={h} (位置 j=k-extra={k - w.cut.extra})"
      pos := shift pos w.size w.cut.extra (k - w.cut.extra) h
      ps := qs
      segIdx := segIdx + 1

def dumpPerPen (origPens : List (Pen ℚ)) : IO Unit := do
  IO.println "\n================ 16 笔见证逐笔（原笔 1..16）演进 ================"
  for (p, i) in origPens.zipIdx do
    IO.println s!"原笔 {i} ({i}→{i+1}): {fmtPen p}"
  IO.println "\n--- 逐笔前缀 k=1..16 各候选状态 ---"
  for k in [1 : origPens.length + 1] do
    let sub := origPens.take k
    let c7 := projRows (traceB81 sub 0)
    let gn := projRows (traceGateNext sub 0)
    let gb := projRows (traceGateBoth sub 0)
    let gc := projRows (traceGateCur sub 0)
    let fmt (rs : List SegRow) := "[" ++ String.intercalate ", " (rs.map fun (a,b,t) => s!"({a}→{b} {fmtK t})") ++ "]"
    IO.println s!"读完原笔 {k-1} (共 {k} 笔, 顶点 0..{k}): C7={fmt c7} | GateNext={fmt gn} | GateBoth={fmt gb} | GateCur={fmt gc}"
    -- 检查 C7 与 GateNext/GateBoth 在第 2 段上的局部候选细节
    if k ≥ 8 then
      match winner81 0 0 sub with
      | none => pure ()
      | some w1 =>
        let k1 := w1.row.confirmIdx.getD 0
        let (qs1, h1) := reduceB w1.cut w1.row.seg.endedBy k1 (sub.drop (w1.size + 1))
        let pos1 := shift (0 + ·) w1.size w1.cut.extra (k1 - w1.cut.extra) h1
        let raw6ok := rawStartValid sub 6
        let c7_w2 := winner81 0 0 qs1
        let gn_w2 := winnerGate gateNext sub pos1 qs1
        let gb_w2 := winnerGate gateBoth sub pos1 qs1
        IO.println s!"    段1确认后: w1.extra={w1.cut.extra}, h1(sweep)={h1}, qs1长={qs1.length}, qs1={fmtPensWithPos pos1 qs1}"
        let fmtW (ow : Option (Win ℚ)) := match ow with
          | none => "none"
          | some w => s!"some(origEnd={pos1 w.size}, kind={fmtK w.row.seg.endedBy}, extra={w.cut.extra})"
        IO.println s!"    段2候选: C7.win2={fmtW c7_w2}, GateNext.win2={fmtW gn_w2}, GateBoth.win2={fmtW gb_w2}, rawStartValid(6)={raw6ok}"

def main : IO Unit := do
  let ps := pensOfRat (toRatList vv16)
  dumpPerPen ps
  dumpSteps "组合候选 7 (Combo)" FM33.ComboGate.gateNone ps
  dumpSteps "ComboGateNext" gateNext ps
  dumpSteps "ComboGateBoth" gateBoth ps
  dumpSteps "ComboGateCur" gateCur ps
