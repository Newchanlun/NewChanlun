import ChanExplore.ExpandUpper

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine
open ChanExplore.DropNine ChanExplore.LevelRelations ChanExplore.ExpandUpper

def fmtCuts (cuts : List (List Nat)) : String :=
  "[" ++ String.intercalate "," (cuts.map fun row =>
    "[" ++ String.intercalate "," (row.map toString) ++ "]") ++ "]"

def parseNatList (s : String) : List Nat :=
  let t := s.trimAscii.toString
  let inner :=
    if t.startsWith "[" && t.endsWith "]" then
      ((t.drop 1).dropEnd 1).toString
    else t
  if inner.trimAscii.isEmpty then []
  else (inner.splitOn ",").filterMap fun part => part.trimAscii.toString.toNat?

def main : IO Unit := do
  let path := "/Volumes/AgentStorage/fm/tmp/fm-pre-2476-nine/samples_2476.txt"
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
  if mismatches > 0 then
    IO.Process.exit 1
