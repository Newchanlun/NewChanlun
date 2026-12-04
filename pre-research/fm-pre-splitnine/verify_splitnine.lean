import ChanExplore.SplitNine

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine

def runTowerFull (r : BlockRule.{0}) (xs : List (Seg Nat)) : List (List Nat) × Bool :=
  let rec go (k : Nat) (s : Stage Nat) (fuel : Nat) : List (List Nat) × Bool := Id.run do
    let mut cuts := [0]
    for _ in List.range (s.items.length + 1) do
      let past := cuts.reverse.tail
      let i := cuts.getLast!
      let es := r.ends k s.items past i
      if es.isEmpty then break
      match (es.filter (fun e => r.preferred k s.items past i e.1)).map Prod.fst with
      | [j] => cuts := cuts ++ [j]
      | _ => return ([], false)
    if cuts.length == 1 then return ([], false)
    let raw := cuts.map (s.raw[·]!)
    let some (lc, up) := s.ascend .firstSegment raw | return ([], false)
    if !(DeterministicBlocks r k s.items lc) then return ([], false)
    let l1Seed := if k == 0 then (firstSeedFrom up.items 0).isSome else false
    match fuel with
    | 0 => return ([raw], l1Seed)
    | f + 1 =>
      let (rest, _) := go (k + 1) up f
      return (raw :: rest, l1Seed)
  go 0 ⟨xs, List.range (xs.length + 1)⟩ (xs.length + 1)

def hasUnseededLastBlock (xs : List (Seg Nat)) (row : List Nat) : Bool :=
  let rec go : List Nat → Bool
    | [] | [_] => false
    | i :: j1 :: rest =>
      match firstSeedFrom xs i with
      | some s =>
        if nineAt xs s && j1 == s + 3 then
          match rest with
          | j2 :: j3 :: tail =>
            if j2 == s + 6 && j3 == s + 9 then
              !(Center.CanSeedCenter xs (s + 6)) || go (j3 :: tail)
            else go (j1 :: j2 :: j3 :: tail)
          | _ => false
        else go (j1 :: rest)
      | none => go (j1 :: rest)
  termination_by l => l.length
  go row

def fmtRows (rows : List (List Nat)) : String :=
  "[" ++ String.intercalate "," (rows.map fun row =>
    "[" ++ String.intercalate "," (row.map toString) ++ "]") ++ "]"

def parsePs (s : String) : List Nat :=
  let inner := (s.drop 1).dropEnd 1
  if inner.isEmpty then [] else (inner.toString.splitOn ",").map String.toNat!

def checkLine (line : String) : Except String Unit := do
  let parts := (line.splitOn " | ").map (·.trimAscii.toString)
  if parts.length != 5 then throw s!"bad parts count {parts.length}: {line}"
  let ps := parsePs parts[0]!
  let xs := segsOfPrices ps
  let (cRows, cL1) := runTowerFull carryDef xs
  let (sRows, sL1) := runTowerFull splitNineRule xs
  let (rRows, rL1) := runTowerFull regroupRule xs
  if fmtRows cRows != parts[1]! then
    throw s!"CARRY mismatch on {ps}: C++='{parts[1]!}' Lean='{fmtRows cRows}'"
  if fmtRows sRows != parts[2]! then
    throw s!"SPLITNINE mismatch on {ps}: C++='{parts[2]!}' Lean='{fmtRows sRows}'"
  if fmtRows rRows != parts[3]! then
    throw s!"REGROUP mismatch on {ps}: C++='{parts[3]!}' Lean='{fmtRows rRows}'"
  -- Also directly verify Lean collapseNineSplits on L0 matches carryDef L0!
  let colMatch := match cRows, sRows with
    | [], [] => true
    | rc :: _, rs :: _ => collapseNineSplits xs rs == rc
    | _, _ => false
  if !colMatch then
    throw s!"COLLAPSE mismatch on {ps}: carry={cRows} split={sRows}"
  let lastUns := match sRows with
    | rs :: _ => hasUnseededLastBlock xs rs
    | [] => false
  let gotMeta :=
    s!"{if cL1 then 1 else 0} {if sL1 then 1 else 0} {if rL1 then 1 else 0} {if lastUns then 1 else 0}"
  if gotMeta != parts[4]! then
    throw s!"META mismatch on {ps}: C++='{parts[4]!}' Lean='{gotMeta}'"
  pure ()

def main (args : List String) : IO Unit := do
  let content ← IO.FS.readFile args[0]!
  let lines := (content.trimAscii.toString.splitOn "\n").filter (· != "")
  let mut checked := 0
  for line in lines do
    match checkLine line with
    | .ok () => checked := checked + 1
    | .error err => throw <| IO.userError err
  IO.println s!"LEAN_ORACLE_OK: verified {checked} samples (carryDef + splitNineRule + regroupRule towers, DeterministicBlocks, collapseNineSplits, L1 seed, lastUnseeded, exact match)."
