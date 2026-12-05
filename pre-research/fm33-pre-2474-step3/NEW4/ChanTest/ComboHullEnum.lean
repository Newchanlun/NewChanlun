import ChanExplore.ComboHull
import ChanTest.ClosedFixtures

namespace FM33.Table2474.ComboHullEnum

open Chan.Defs.Base Chan.Defs.Alt FM33.ComboHull

def fmtKind : Option SegTermKind → String
  | none => "O"
  | some .noGap => "N"
  | some .secondFractal => "F"

structure Witness where
  firstDir : Dir
  vertices : List Int
  origStart : Nat
  origEnd : Nat
  segDir : Dir
  endedBy : Option SegTermKind
  redLo : Int
  redHi : Int
  actLo : Int
  actHi : Int
  allRows : List (Nat × Nat × Option SegTermKind)

def fmtWitness (w : Witness) : String :=
  let rowsStr := "[" ++ String.intercalate ", "
    (w.allRows.map fun (a, b, k) => s!"({a}→{b} {fmtKind k})") ++ "]"
  let dStr := if w.firstDir = .up then "UP" else "DN"
  let sdStr := if w.segDir = .up then "up" else "down"
  s!"dir={dStr} n={w.vertices.length - 1} v={w.vertices} seg=({w.origStart}→{w.origEnd} {sdStr} {fmtKind w.endedBy}) red=[{w.redLo},{w.redHi}] act=[{w.actLo},{w.actHi}] trace={rowsStr}"

structure Stats where
  totalChains : Nat := 0
  invalid : Nat := 0
  noneActual : Nat := 0
  chainsWithConf : Nat := 0
  confirmedSegs : Nat := 0
  mismatchConfSegs : Nat := 0
  mismatchConfNoGap : Nat := 0
  mismatchConfSecondFrac : Nat := 0
  chainsWithMismatchConf : Nat := 0
  openSegs : Nat := 0
  mismatchOpenSegs : Nat := 0
  firstConf : Option Witness := none
  firstOpen : Option Witness := none

def Stats.merge (a b : Stats) : Stats :=
  { totalChains := a.totalChains + b.totalChains
    invalid := a.invalid + b.invalid
    noneActual := a.noneActual + b.noneActual
    chainsWithConf := a.chainsWithConf + b.chainsWithConf
    confirmedSegs := a.confirmedSegs + b.confirmedSegs
    mismatchConfSegs := a.mismatchConfSegs + b.mismatchConfSegs
    mismatchConfNoGap := a.mismatchConfNoGap + b.mismatchConfNoGap
    mismatchConfSecondFrac := a.mismatchConfSecondFrac + b.mismatchConfSecondFrac
    chainsWithMismatchConf := a.chainsWithMismatchConf + b.chainsWithMismatchConf
    openSegs := a.openSegs + b.openSegs
    mismatchOpenSegs := a.mismatchOpenSegs + b.mismatchOpenSegs
    firstConf := a.firstConf.orElse (fun _ => b.firstConf)
    firstOpen := a.firstOpen.orElse (fun _ => b.firstOpen) }

def assess (firstDir : Dir) (st : Stats) (xs : List Int) : Stats := Id.run do
  let ps := FM33.Eval.fromDir firstDir xs
  if !FM33.Eval.loyal xs ps then
    return { st with totalChains := st.totalChains + 1, invalid := st.invalid + 1 }
  let hs := traceHull ps 0
  let mut noneAct := st.noneActual
  let mut confSegs := st.confirmedSegs
  let mut misConf := st.mismatchConfSegs
  let mut misNoGap := st.mismatchConfNoGap
  let mut misSec := st.mismatchConfSecondFrac
  let mut openSegs := st.openSegs
  let mut misOpen := st.mismatchOpenSegs
  let mut firstConf := st.firstConf
  let mut firstOpen := st.firstOpen
  let mut hasConf := false
  let mut hasMisConf := false
  for h in hs do
    let red := h.row.seg.toSeg.range
    match h.actualRange with
    | none =>
      noneAct := noneAct + 1
    | some act =>
      let diff := (red.lo != act.lo) || (red.hi != act.hi)
      match h.row.seg.endedBy with
      | some k =>
        hasConf := true
        confSegs := confSegs + 1
        if diff then
          hasMisConf := true
          misConf := misConf + 1
          if k = .noGap then misNoGap := misNoGap + 1 else misSec := misSec + 1
          if firstConf.isNone then
            let rows := hs.map fun x => (x.origStart, x.origEnd, x.row.seg.endedBy)
            firstConf := some ⟨firstDir, xs, h.origStart, h.origEnd, h.row.seg.a.dir, some k,
              red.lo, red.hi, act.lo, act.hi, rows⟩
      | none =>
        openSegs := openSegs + 1
        if diff then
          misOpen := misOpen + 1
          if firstOpen.isNone then
            let rows := hs.map fun x => (x.origStart, x.origEnd, x.row.seg.endedBy)
            firstOpen := some ⟨firstDir, xs, h.origStart, h.origEnd, h.row.seg.a.dir, none,
              red.lo, red.hi, act.lo, act.hi, rows⟩
  return {
    totalChains := st.totalChains + 1
    invalid := st.invalid
    noneActual := noneAct
    chainsWithConf := st.chainsWithConf + hasConf.toNat
    confirmedSegs := confSegs
    mismatchConfSegs := misConf
    mismatchConfNoGap := misNoGap
    mismatchConfSecondFrac := misSec
    chainsWithMismatchConf := st.chainsWithMismatchConf + hasMisConf.toNat
    openSegs := openSegs
    mismatchOpenSegs := misOpen
    firstConf := firstConf
    firstOpen := firstOpen }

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

def runDirAtN (firstDir : Dir) (n : Nat) : IO Stats := do
  let up := firstDir = .up
  let tasks : List (Task Stats) :=
    if n < 2 then
      (List.range 6).map fun x =>
        Task.spawn (prio := .dedicated) fun _ =>
          visit firstDir n x up [Int.ofNat x] {}
    else
      (List.range 6).flatMap fun x =>
        (List.range 6).filterMap fun y =>
          if (if up then x < y else y < x) then
            some (Task.spawn (prio := .dedicated) fun _ =>
              visit firstDir (n - 1) y (!up) [Int.ofNat y, Int.ofNat x] {})
          else none
  let mut acc : Stats := {}
  for t in tasks do
    acc := acc.merge t.get
  let dp := totalByDP up n
  unless acc.totalChains == dp && acc.invalid == 0 && acc.noneActual == 0 do
    throw (IO.userError s!"校验失败 dir={if up then "UP" else "DN"} n={n} total={acc.totalChains} dp={dp} invalid={acc.invalid} noneActual={acc.noneActual}")
  return acc

def showStats (tag : String) (s : Stats) : IO Unit := do
  IO.println s!"{tag}: chains={s.totalChains} chainsWithConf={s.chainsWithConf} confSegs={s.confirmedSegs} mismatchConf={s.mismatchConfSegs} (noGap={s.mismatchConfNoGap}, secFrac={s.mismatchConfSecondFrac}) chainsWithMisConf={s.chainsWithMismatchConf} openSegs={s.openSegs} mismatchOpen={s.mismatchOpenSegs}"
  if let some w := s.firstConf then
    IO.println s!"  shortestConf: {fmtWitness w}"
  if let some w := s.firstOpen then
    IO.println s!"  shortestOpen: {fmtWitness w}"

def runRange (minN maxN : Nat) (bothDirs : Bool) : IO Unit := do
  let mut grandUp : Stats := {}
  let mut grandDn : Stats := {}
  for n in [minN : maxN + 1] do
    let sUp ← runDirAtN .up n
    grandUp := grandUp.merge sUp
    IO.println s!"[UP] n={n} chains={sUp.totalChains} confSegs={sUp.confirmedSegs} mismatchConf={sUp.mismatchConfSegs} chainsWithMisConf={sUp.chainsWithMismatchConf} openSegs={sUp.openSegs} mismatchOpen={sUp.mismatchOpenSegs}"
    if bothDirs then
      let sDn ← runDirAtN .down n
      grandDn := grandDn.merge sDn
      IO.println s!"[DN] n={n} chains={sDn.totalChains} confSegs={sDn.confirmedSegs} mismatchConf={sDn.mismatchConfSegs} chainsWithMisConf={sDn.chainsWithMismatchConf} openSegs={sDn.openSegs} mismatchOpen={sDn.mismatchOpenSegs}"
  showStats s!"=== UP TOTAL (n={minN}..{maxN}) ===" grandUp
  if bothDirs then
    showStats s!"=== DN TOTAL (n={minN}..{maxN}) ===" grandDn
    let both := grandUp.merge grandDn
    showStats s!"=== BOTH DIRS TOTAL (n={minN}..{maxN}) ===" both

end FM33.Table2474.ComboHullEnum

def main (args : List String) : IO Unit :=
  match args with
  | [minStr, maxStr, "both"] =>
    FM33.Table2474.ComboHullEnum.runRange (minStr.toNat?.getD 1) (maxStr.toNat?.getD 10) true
  | [maxStr, "both"] =>
    FM33.Table2474.ComboHullEnum.runRange 1 (maxStr.toNat?.getD 10) true
  | [maxStr] =>
    FM33.Table2474.ComboHullEnum.runRange 1 (maxStr.toNat?.getD 10) false
  | _ =>
    FM33.Table2474.ComboHullEnum.runRange 1 10 true
