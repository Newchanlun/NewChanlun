import ChanExplore.Candidates2474
import ChanTest.ClosedFixtures

namespace FM33.Table2474.Enum

open Chan.Defs.Base Chan.Defs.Alt FM33.Table2474

abbrev EpRow := Nat × Nat × Bool

def toEp (rs : List SegRow) : List EpRow :=
  rs.map fun (a, b, k) => (a, b, k.isSome)

def toConf (rs : List SegRow) : List SegRow :=
  rs.filter fun (_, _, k) => k.isSome

def fmtKind : Option SegTermKind → String
  | none => "O"
  | some .noGap => "N"
  | some .secondFractal => "F"

def fmtRows (rs : List SegRow) : String :=
  "[" ++ String.intercalate ", " (rs.map fun (a, b, k) => s!"({a}→{b} {fmtKind k})") ++ "]"

structure PairStat where
  diffFull : Nat := 0
  diffEp : Nat := 0
  diffConf : Nat := 0
  firstFull : Option (List Int × List SegRow × List SegRow) := none
  firstEp : Option (List Int × List SegRow × List SegRow) := none
  firstConf : Option (List Int × List SegRow × List SegRow) := none

def PairStat.record (st : PairStat) (xs : List Int) (ra rb : List SegRow) : PairStat :=
  let dFull := ra != rb
  let dEp := toEp ra != toEp rb
  let dConf := toConf ra != toConf rb
  { diffFull := st.diffFull + dFull.toNat
    diffEp := st.diffEp + dEp.toNat
    diffConf := st.diffConf + dConf.toNat
    firstFull := if dFull && st.firstFull.isNone then some (xs, ra, rb) else st.firstFull
    firstEp := if dEp && st.firstEp.isNone then some (xs, ra, rb) else st.firstEp
    firstConf := if dConf && st.firstConf.isNone then some (xs, ra, rb) else st.firstConf }

def PairStat.merge (a b : PairStat) : PairStat :=
  { diffFull := a.diffFull + b.diffFull
    diffEp := a.diffEp + b.diffEp
    diffConf := a.diffConf + b.diffConf
    firstFull := a.firstFull.orElse (fun _ => b.firstFull)
    firstEp := a.firstEp.orElse (fun _ => b.firstEp)
    firstConf := a.firstConf.orElse (fun _ => b.firstConf) }

structure Stats where
  total : Nat := 0
  invalid : Nat := 0
  p47 : PairStat := {}
  p48 : PairStat := {}
  p78 : PairStat := {}
  p48b : PairStat := {}
  p78b : PairStat := {}
  p88b : PairStat := {}

def Stats.merge (a b : Stats) : Stats :=
  { total := a.total + b.total
    invalid := a.invalid + b.invalid
    p47 := a.p47.merge b.p47
    p48 := a.p48.merge b.p48
    p78 := a.p78.merge b.p78
    p48b := a.p48b.merge b.p48b
    p78b := a.p78b.merge b.p78b
    p88b := a.p88b.merge b.p88b }

def assess (firstDir : Dir) (st : Stats) (xs : List Int) : Stats := Id.run do
  let ps := FM33.Eval.fromDir firstDir xs
  if !FM33.Eval.loyal xs ps then
    return { st with total := st.total + 1, invalid := st.invalid + 1 }
  let r4 := runC4 ps 0
  let r7 := runC7 ps 0
  let r8 := runC8 ps 0
  let r8b := runC8b ps 0
  return {
    total := st.total + 1
    invalid := st.invalid
    p47 := st.p47.record xs r4 r7
    p48 := st.p48.record xs r4 r8
    p78 := st.p78.record xs r7 r8
    p48b := st.p48b.record xs r4 r8b
    p78b := st.p78b.record xs r7 r8b
    p88b := st.p88b.record xs r8 r8b }

def visit (firstDir : Dir) (remaining : Nat) (x : Nat) (up : Bool)
    (rev : List Int) (st : Stats) : Stats :=
  match remaining with
  | 0 => assess firstDir st rev.reverse
  | n + 1 => Id.run do
    let mut st := st
    for y in [:6] do
      if (if up then x < y else y < x) then
        st := visit firstDir n y (!up) (Int.ofNat y :: rev) st
    return st

def totalByDP (firstUp : Bool) (n : Nat) : Nat := Id.run do
  let mut counts := Array.replicate 6 1
  for i in [:n] do
    let stepUp := if i % 2 = 0 then firstUp else !firstUp
    counts := (List.range 6).toArray.map fun y =>
      (List.range 6).foldl (fun sum x =>
        if (if stepUp then x < y else y < x) then sum + counts[x]! else sum) 0
  return counts.foldl (· + ·) 0

def showPair (label : String) (p : PairStat) : IO Unit := do
  IO.println s!"  {label}: diffFull={p.diffFull} diffEp={p.diffEp} diffConf={p.diffConf}"
  if let some (xs, ra, rb) := p.firstFull then
    IO.println s!"    shortestFull: {xs} A={fmtRows ra} B={fmtRows rb}"
  if let some (xs, ra, rb) := p.firstEp then
    IO.println s!"    shortestEp:   {xs} A={fmtRows ra} B={fmtRows rb}"
  if let some (xs, ra, rb) := p.firstConf then
    IO.println s!"    shortestConf: {xs} A={fmtRows ra} B={fmtRows rb}"

def runRange (maxN : Nat) (bothDirs : Bool) : IO Unit := do
  let mut grandUp : Stats := {}
  let mut grandDn : Stats := {}
  for n in [1 : maxN + 1] do
    let mut sUp : Stats := {}
    for x in [:6] do
      sUp := visit .up n x true [Int.ofNat x] sUp
    let dpUp := totalByDP true n
    unless sUp.total == dpUp && sUp.invalid == 0 do
      throw (IO.userError s!"UP 枚举校验失败 n={n} total={sUp.total} dp={dpUp} invalid={sUp.invalid}")
    grandUp := grandUp.merge sUp
    IO.println s!"[UP] n={n} total={sUp.total} (4,7)={sUp.p47.diffFull}/{sUp.p47.diffEp}/{sUp.p47.diffConf} (4,8)={sUp.p48.diffFull}/{sUp.p48.diffEp}/{sUp.p48.diffConf} (7,8)={sUp.p78.diffFull}/{sUp.p78.diffEp}/{sUp.p78.diffConf} (4,8b)={sUp.p48b.diffFull} (7,8b)={sUp.p78b.diffFull} (8,8b)={sUp.p88b.diffFull}"
    if bothDirs then
      let mut sDn : Stats := {}
      for x in [:6] do
        sDn := visit .down n x false [Int.ofNat x] sDn
      let dpDn := totalByDP false n
      unless sDn.total == dpDn && sDn.invalid == 0 do
        throw (IO.userError s!"DN 枚举校验失败 n={n}")
      grandDn := grandDn.merge sDn
      IO.println s!"[DN] n={n} total={sDn.total} (4,7)={sDn.p47.diffFull}/{sDn.p47.diffEp}/{sDn.p47.diffConf} (4,8)={sDn.p48.diffFull}/{sDn.p48.diffEp}/{sDn.p48.diffConf} (7,8)={sDn.p78.diffFull}/{sDn.p78.diffEp}/{sDn.p78.diffConf} (4,8b)={sDn.p48b.diffFull} (7,8b)={sDn.p78b.diffFull} (8,8b)={sDn.p88b.diffFull}"
  IO.println s!"=== UP TOTAL (n=1..{maxN}) total={grandUp.total} ==="
  showPair "(4, 7)" grandUp.p47
  showPair "(4, 8)" grandUp.p48
  showPair "(7, 8)" grandUp.p78
  showPair "(4, 8b)" grandUp.p48b
  showPair "(7, 8b)" grandUp.p78b
  showPair "(8, 8b)" grandUp.p88b
  if bothDirs then
    let both := grandUp.merge grandDn
    IO.println s!"=== BOTH DIRS TOTAL (n=1..{maxN}) total={both.total} ==="
    showPair "(4, 7)" both.p47
    showPair "(4, 8)" both.p48
    showPair "(7, 8)" both.p78
    showPair "(4, 8b)" both.p48b
    showPair "(7, 8b)" both.p78b
    showPair "(8, 8b)" both.p88b

end FM33.Table2474.Enum

def main (args : List String) : IO Unit :=
  match args with
  | [nStr, "both"] => FM33.Table2474.Enum.runRange (nStr.toNat?.getD 7) true
  | [nStr] => FM33.Table2474.Enum.runRange (nStr.toNat?.getD 7) false
  | _ => FM33.Table2474.Enum.runRange 9 true
