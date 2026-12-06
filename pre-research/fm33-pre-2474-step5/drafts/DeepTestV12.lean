import ChanExplore.Step5Variants
import ChanExplore.ComboGate
import ChanExplore.RawValid
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474 (SegRow projRows runC1)
open FM33.Absorb (Cut Row Win sizes openRow splice? confirmedRows)
open FM33.Absorb.B (shift rowAt)
open FM33.Combo (breakPure81)
open FM33.Combo.Variants (traceBWith traceD3 reduceB1)
open FM33.ComboGate (traceGateNext)
open FM33.Step4 (RawSegValid)
open FM33.Step5

-- 附加测试：V10_StrictMark（首笔并入 mark 去掉等号 p.stop = L，其余同 D3）
section Extra
variable {P : Type _} [LinearOrder P]

def markStrict (d : Dir) (tip L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    if p.dir ≠ d then
      if p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme then last
      else if advances d L p.stop.pivot.extreme then
        markStrict d tip p.stop.pivot.extreme (i + 1) i ps
      else markStrict d tip L (i + 1) last ps
    else markStrict d tip L (i + 1) last ps

def cutAtStrict (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) : Option (Cut P) := do
  let j := markStrict d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)
  if j = 0 then return ⟨f, 0⟩
  let p ← (f :: xs)[j]?
  let g ← splice? f p
  return ⟨g, j⟩

def atTimeStrictMark (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakPure81 a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    let c ← if r = .noGap then cutAtStrict a.dir f after.tail k else some ⟨f, 0⟩
    return ⟨⟨s, i + carry + n, some k⟩, n, c⟩

def walkStrictMark (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match ps.inits.findSome? (atTimeStrictMark 0 0) with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkStrictMark (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

def traceStrictMark (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkStrictMark (start + ·) ps ps.length

-- 附加测试：V12a + V14Strict
def traceV12aStrictSweep (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkTieL reduceB1Strict (start + ·) ps ps.length

-- 附加测试：V12b 不并首笔里的 mark 改严格等检查；以及 V12b + V14Strict
def traceV12bNoTieSweep (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := pens.drop start
  walkTieBase (start + ·) ps ps.length

end Extra

def fmtDir (d : Dir) : String := if d = .up then "UP" else "DN"
def fmtK : Option SegTermKind → String | none => "O" | some .noGap => "N" | some .secondFractal => "F"
def fmtRows (rs : List SegRow) : String :=
  "[" ++ String.intercalate "," (rs.map fun (a,b,k) => s!"({a}->{b},{fmtK k})") ++ "]"
def isPrefix {α} [BEq α] (xs ys : List α) : Bool := xs == ys.take xs.length

def nextSeed (s : Nat) : Nat := (48271 * s) % 2147483647
def genRandom (seed : Nat) (n : Nat) (maxP : Nat) (firstUp : Bool) : Nat × List Int := Id.run do
  let mut s := nextSeed seed
  let mut x := if firstUp then s % maxP else 1 + (s % maxP)
  let mut rev : List Int := [Int.ofNat x]
  let mut up := firstUp
  for _ in [:n] do
    s := nextSeed s
    let y := if up then x + 1 + (s % (maxP - x)) else s % x
    x := y; up := !up; rev := Int.ofNat x :: rev
  return (s, rev.reverse)

structure Res where
  total : Nat := 0
  badC : Nat := 0
  badO : Nat := 0
  rw : Nat := 0
  diffM : Nat := 0
  diffD3 : Nat := 0
  diffGN : Nat := 0
  wBadC : Option String := none
  wBadO : Option String := none
  wRw : Option String := none
  deriving Inhabited

def Res.merge (a b : Res) : Res :=
  { total := a.total + b.total, badC := a.badC + b.badC, badO := a.badO + b.badO,
    rw := a.rw + b.rw, diffM := a.diffM + b.diffM, diffD3 := a.diffD3 + b.diffD3,
    diffGN := a.diffGN + b.diffGN,
    wBadC := a.wBadC.orElse (fun _ => b.wBadC),
    wBadO := a.wBadO.orElse (fun _ => b.wBadO),
    wRw := a.wRw.orElse (fun _ => b.wRw) }

def chkFast (tr : List (Pen Int) → Nat → List (Row Int)) (dir : Dir) (xs : List Int) (st : Res) : Res := Id.run do
  let ps := FM33.Eval.fromDir dir xs
  let rows := tr ps 0
  let srows := projRows rows
  let mut bc := false; let mut bo := false
  for r in srows do
    if !decide (RawSegValid ps r) then
      if r.2.2.isSome then bc := true else bo := true
  -- Check last-step append stability + every prefix if short
  let mut rw := false; let mut rwK := 0
  let fullConf := projRows (confirmedRows rows)
  let pre := ps.take (ps.length - 1)
  let preConf := projRows (confirmedRows (tr pre 0))
  if !isPrefix preConf fullConf then rw := true; rwK := ps.length - 1
  let mrows := runC1 ps 0
  let d3rows := projRows (traceD3 ps 0)
  return {
    total := st.total + 1
    badC := st.badC + bc.toNat
    badO := st.badO + bo.toNat
    rw := st.rw + rw.toNat
    diffM := st.diffM + (srows != mrows).toNat
    diffD3 := st.diffD3 + (srows != d3rows).toNat
    diffGN := st.diffGN
    wBadC := if bc && st.wBadC.isNone then some s!"{fmtDir dir} {xs} => {fmtRows srows}" else st.wBadC
    wBadO := if bo && st.wBadO.isNone then some s!"{fmtDir dir} {xs} => {fmtRows srows}" else st.wBadO
    wRw := if rw && st.wRw.isNone then
      some s!"{fmtDir dir} {xs} k={rwK}: pre={fmtRows preConf} full={fmtRows fullConf}"
      else st.wRw
  }

def runRandHeavy (name : String) (tr : List (Pen Int) → Nat → List (Row Int)) (perLenDir : Nat) : IO Unit := do
  -- Test small price ranges (maxP = 3, 4, 5, 6, 8) where ties happen very frequently!
  let configs := [(20261205, 4), (20265555, 5), (20261205, 8), (20269999, 16)]
  let mut tasks : List (Task Res) := []
  for (base, maxP) in configs do
    for n in [10:25] do
      let t := Task.spawn fun _ => Id.run do
        let mut st : Res := {}
        let mut seed := (base + n * 1000003 + maxP * 97) % 2147483647
        for dir in [Dir.up, .down] do
          for _ in [:perLenDir] do
            let (next, xs) := genRandom seed n maxP (dir == .up)
            seed := next
            st := chkFast tr dir xs st
        return st
      tasks := tasks ++ [t]
  let mut grand : Res := {}
  for t in tasks do
    grand := grand.merge t.get
  IO.println s!"[{name}] tot={grand.total} badC={grand.badC} badO={grand.badO} rw={grand.rw} dMain={grand.diffM} dD3={grand.diffD3}"
  if let some w := grand.wBadC then IO.println s!"  badC: {w}"
  if let some w := grand.wBadO then IO.println s!"  badO: {w}"
  if let some w := grand.wRw then IO.println s!"  rw:   {w}"
  (← IO.getStdout).flush

def main : IO Unit := do
  -- 1. 针对性检查 V12b 是否存在 mid ≠ [] 且确认笔起价并列导致的稳定性或 RawValid 失败
  -- 构造: up段 0->3 (tip=5), f=5->1(base=1), s=1->4, t=4->3(并入,L=3), u=3->5, v=5->2(起价=5,base<=2<L=3,V12b跳过入mid!),
  --      w=2->5, x=5->0(起价=5破base=1,V12b确认第一段! j=4!), y=0->4, z=4->2(sweep1改写x为5->2!)
  let targeted : List (String × Dir × List Int) := [
    ("T1_v12b_mid_tie_confirm_sweep", .up, [0,2,1,5, 1,4,3, 5,2, 5,0, 4,2, 4,1, 3,0]),
    ("T2_v12b_mid_tie_confirm_raw",   .up, [0,2,1,5, 1,4,3, 5,2, 5,0, 4,3, 5,2, 4,0]),
    ("T3_v12b_mid_tie_confirm_rw",    .up, [0,2,1,5, 1,4,3, 5,2, 5,0, 4,1]),
    ("T4_v12b_mid_tie_rw2",           .up, [0,2,1,5, 1,4,3, 5,2, 5,0, 5,1])
  ]
  IO.println "=== TARGETED V12b PROBES ==="
  for (lbl, d, xs) in targeted do
    let ps := FM33.Eval.fromDir d xs
    let full := traceV12b ps 0
    let mut bad := false
    for r in projRows full do
      if !decide (RawSegValid ps r) then bad := true
    let mut rwK := 0
    for k in [3:ps.length] do
      if !isPrefix (projRows (confirmedRows (traceV12b (ps.take k) 0))) (projRows (confirmedRows full)) then
        rwK := k; break
    IO.println s!"{lbl}: full={fmtRows (projRows full)} rawBad={bad} rwK={rwK}"
    if rwK > 0 then
      IO.println s!"  pre(k={rwK})={fmtRows (projRows (confirmedRows (traceV12b (ps.take rwK) 0)))}"
  (← IO.getStdout).flush
  IO.println "=== HEAVY RANDOM (P4, P5, P8, P16, n=10..24, 24000 chains each) ==="
  runRandHeavy "V12a_TieAtL" traceV12a 200
  runRandHeavy "V12a_FullSweep" traceV12aSweep 200
  runRandHeavy "V12b_TieAtBase" traceV12b 200
  runRandHeavy "V14_StrictSweep1" traceV14Strict 200
  runRandHeavy "V12a_StrictSweep1" traceV12aStrictSweep 200
  runRandHeavy "V10_StrictMark" traceStrictMark 200
