import ChanExplore.ComboVariants
import ChanExplore.ComboGate
import ChanExplore.Candidates2474
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Combo.Variants (traceD3 traceD1 traceD2)
open FM33.Table2474 (SegRow projRows runC1 runC3 runC4 runC7 runC8b)
open FM33.Step4 (rawSlice)

def fmtK : Option SegTermKind → String
  | none => "O"
  | some .noGap => "N"
  | some .secondFractal => "F"

def fmtRs (rs : List SegRow) : String :=
  "[" ++ String.intercalate ", " (rs.map fun (a, b, k) => s!"({a}->{b} {fmtK k})") ++ "]"

def checkD3 (dir : Dir) (xs : List Int) : IO Unit := do
  let ps := FM33.Eval.fromDir dir xs
  let loyal := FM33.Eval.loyal xs ps
  let rD3 := projRows (traceD3 ps 0)
  let rC7 := projRows (FM33.Combo.traceB81 ps 0)
  IO.println s!"loyal={loyal} n={ps.length}"
  IO.println s!"C7 = {fmtRs rC7}"
  IO.println s!"D3 = {fmtRs rD3}"
  for (s, e, k) in rD3 do
    let sl := rawSlice ps s e
    let ok := (segmentOfPens s k sl).isSome
    if !ok then
      IO.println s!"  D3 RAW VIOLATION: ({s}->{e} {fmtK k}), first3={(sl.take 3).map fun p => (p.range.lo, p.range.hi)}"

def main : IO Unit := do
  let xs : List Int := [0, 9, 5, 10, 8, 10, 6, 9, 8, 10, 5, 10, 4, 9, 0, 2, 1, 8, 6, 10, 5, 8, 4]
  checkD3 .up xs
  let ps := FM33.Eval.fromDir .up xs
  let w1 := FM33.Combo.winner81 0 0 ps
  match w1 with
  | none => IO.println "w1 = none"
  | some w =>
    let k := w.row.confirmIdx.getD 0
    let (qs, h) := FM33.Combo.Variants.reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
    IO.println s!"w1: size={w.size} extra={w.cut.extra} k={k} h={h}"
    IO.println s!"qs = {qs.map fun p => (p.range.lo, p.range.hi)}"
    let brk36 := FM33.Combo.breakPure81 .down (qs.take 3) (qs.drop 3 |>.take 3)
    IO.println s!"brk36 on 3..9 = {fmtK brk36}"
    IO.println s!"seg36 = {(segmentOfPens 0 brk36 (qs.take 3)).isSome}"
    -- 测试 3..6 为什么没在 8->9 赢：是不是 3->4 = [8,10] 和 5->6 = [6,10] 有什么？
    -- 噢！！段 2 是向下段，3->6 的三笔是 3->4(10->8), 4->5(8->10), 5->6(10->6)!
    -- 它的特征序列（向上笔）只有 4->5=[8,10]，而 6->7=[6,9] 与 4->5=[8,10] 有重叠 [8,9]，
    -- 可是 6->7=[6,9], 7->8=[8,9], 8->9=[8,10]：看 7->8=[8,9] 的止端 8 vs 6->7 的止端 9！
    -- 噢！！段 2 在 3->6 结束时，6->7 的 start=6, stop=9, 7->8 的 start=9, stop=8, 8->9 的 start=8, stop=10!
    -- 看 8->9：p.stop=10，而段 2 的 l = 4->5 = [8,10]；advances .down tip price 中 tip=6，8>=6, 10>=6。
    -- 看 observeBreakFractal81 .down .noGap 6 9 ... [[6,9]] [] false false [7->8, 8->9]:
    -- 吃 7->8 (dir=.down = d): sameSide 不变，second=[[8,9]]，p.dir ≠ d 为 false！
    -- 吃 8->9 (dir=.up ≠ d): pushFeature .down [8,10] [[6,9]] = [[8,10], [6,9]]!
    -- 等等！在 observeBreakFractal81 中，noGap 的分支里，isTurn 是怎么判的？！
    IO.println s!"qs[0..6] = {(qs.take 6).map fun p => (p.dir == .up, p.start.pivot.extreme, p.stop.pivot.extreme)}"

