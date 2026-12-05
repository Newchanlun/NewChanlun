import ChanExplore.ParityAlt

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine
open ChanExplore.DropNine ChanExplore.LevelRelations ChanExplore.ExpandUpper ChanExplore.ParityAlt

def fmtCuts (cuts : List (List Nat)) : String :=
  "[" ++ String.intercalate "," (cuts.map fun row =>
    "[" ++ String.intercalate "," (row.map toString) ++ "]") ++ "]"

def fmtRow (row : List Nat) : String :=
  "[" ++ String.intercalate "," (row.map toString) ++ "]"

def parseNatList (s : String) : List Nat :=
  let t := s.trimAscii.toString
  let inner :=
    if t.startsWith "[" && t.endsWith "]" then
      ((t.drop 1).dropEnd 1).toString
    else t
  if inner.trimAscii.isEmpty then []
  else (inner.splitOn ",").filterMap fun part => part.trimAscii.toString.toNat?

def main : IO Unit := do
  -- Part 1: 155 main samples (C / D / E)
  let path := "/Volumes/AgentStorage/fm/tmp/fm-pre-2476-audit/samples_2476.txt"
  let content ← IO.FS.readFile path
  let lines := (content.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)
  let mut total := 0
  let mut mismatches := 0
  let mut expTwoDiffCarry := 0
  for line in lines do
    let parts := line.splitOn "|"
    if parts.length < 8 then
      IO.println s!"MALFORMED LINE: {line}"
      mismatches := mismatches + 1
    else
      let tag := (parts[0]!).trimAscii.toString
      let ps := parseNatList (parts[1]!)
      let expC := ((parts[2]!).trimAscii.toString.drop 2).toString
      let expS := ((parts[3]!).trimAscii.toString.drop 2).toString
      let expR := ((parts[4]!).trimAscii.toString.drop 2).toString
      let expD := ((parts[5]!).trimAscii.toString.drop 2).toString
      let expExp := ((parts[6]!).trimAscii.toString.drop 4).toString
      let expConst := ((parts[7]!).trimAscii.toString.drop 6).toString
      let segs := segsOfPrices ps
      if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
        let alt : AltSeq Nat := ⟨segs, h⟩
        let gotC := fmtCuts (evalTower (carryNineRule CarryNineParams.default) alt).1
        let gotS := fmtCuts (evalTower splitNineRule alt).1
        let gotR := fmtCuts (evalTower regroupRule alt).1
        let gotD := fmtCuts (evalTower dropRule alt).1
        let gotE2 := fmtCuts (evalTower expandTwoRule alt).1
        let gotExp := if HasExpansionPairIn segs then "1" else "0"
        let gotConst := if HasConstructiveIn segs then "1" else "0"
        total := total + 1
        if gotE2 != gotC then
          expTwoDiffCarry := expTwoDiffCarry + 1
        if gotC != expC || gotS != expS || gotR != expR || gotD != expD ||
           gotExp != expExp || gotConst != expConst then
          mismatches := mismatches + 1
          IO.println s!"MISMATCH [{tag}] ps={ps}:"
          if gotC != expC then IO.println s!"  C: got={gotC} exp={expC}"
          if gotS != expS then IO.println s!"  S: got={gotS} exp={expS}"
          if gotR != expR then IO.println s!"  R: got={gotR} exp={expR}"
          if gotD != expD then IO.println s!"  D: got={gotD} exp={expD}"
          if gotExp != expExp then IO.println s!"  exp: got={gotExp} exp={expExp}"
          if gotConst != expConst then IO.println s!"  const: got={gotConst} exp={expConst}"
      else
        mismatches := mismatches + 1
        IO.println s!"NON-ALTERNATING [{tag}] ps={ps}"
  IO.println s!"ORACLE CROSS-CHECK DONE: total={total}, mismatches={mismatches}, expandTwo_diff_carry={expTwoDiffCarry}"

  -- Part 2: 36 Part G non-alternating L1 samples
  let pathG := "/Volumes/AgentStorage/fm/tmp/fm-pre-2476-audit/samples_2476_g.txt"
  let contentG ← IO.FS.readFile pathG
  let linesG := (contentG.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)
  let mut totalG := 0
  let mut mismatchesG := 0
  for line in linesG do
    let parts := line.splitOn "|"
    if parts.length < 3 then
      IO.println s!"MALFORMED G LINE: {line}"
      mismatchesG := mismatchesG + 1
    else
      let tag := (parts[0]!).trimAscii.toString
      let ps := parseNatList (parts[1]!)
      let expL0 := ((parts[2]!).trimAscii.toString.drop 3).toString
      let segs := segsOfPrices ps
      if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then
        let alt : AltSeq Nat := ⟨segs, h⟩
        let cuts :=
          if tag.startsWith "g_nonAlt_carry_" then (evalTower (carryNineRule CarryNineParams.default) alt).1
          else if tag.startsWith "g_nonAlt_split_" then (evalTower splitNineRule alt).1
          else if tag.startsWith "g_nonAlt_regroup_" then (evalTower regroupRule alt).1
          else if tag.startsWith "g_nonAlt_drop_" then (evalTower dropRule alt).1
          else (evalTower expandTwoRule alt).1
        let row0 := cuts.headD []
        let gotL0 := fmtRow row0
        let altBool := l1AlternatesBool alt row0
        totalG := totalG + 1
        if gotL0 != expL0 || altBool != false then
          mismatchesG := mismatchesG + 1
          IO.println s!"G MISMATCH [{tag}] ps={ps}: gotL0={gotL0} expL0={expL0} l1Alt={altBool}"
      else
        mismatchesG := mismatchesG + 1
        IO.println s!"G NON-ALTERNATING [{tag}] ps={ps}"
  IO.println s!"ORACLE G CROSS-CHECK DONE: totalG={totalG}, mismatchesG={mismatchesG}"

  if mismatches > 0 || mismatchesG > 0 then
    IO.Process.exit 1
