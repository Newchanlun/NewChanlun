import ChanExplore.Regroup

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup

def runTowerFull (r : BlockRule.{0}) (xs : List (Seg Nat)) : List (List Nat) × Bool × List (Nat × Nat) :=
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
  let (rows, l1Seed) := go 0 ⟨xs, List.range (xs.length + 1)⟩ (xs.length + 1)
  let blks := match rows with
    | row0 :: _ => row0.zip row0.tail
    | [] => []
  (rows, l1Seed, blks)

def isPath2Block (xs : List (Seg Nat)) (i j : Nat) : Bool :=
  match firstSeedFrom xs i with
  | none => false
  | some s =>
    let cap := s + 9
    !(cap ≤ j && (Center.window? xs s cap).isSome) &&
      earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j)

def hasConstructiveIn (xs : List (Seg Nat)) (bL bR : Nat) : Bool :=
  if bR - bL < 9 then false
  else
    (List.range (bR - bL + 1)).any fun m =>
      decide (9 ≤ m ∧ m % 2 = 1) &&
        (List.range (bR - bL - m + 1)).any fun d =>
          hasOddTriInnerSplit xs (bL + d) m

def fmtRows (rows : List (List Nat)) : String :=
  "[" ++ String.intercalate "," (rows.map fun row =>
    "[" ++ String.intercalate "," (row.map toString) ++ "]") ++ "]"

def parsePs (s : String) : List Nat :=
  let inner := (s.drop 1).dropEnd 1
  if inner.isEmpty then [] else (inner.toString.splitOn ",").map String.toNat!

def checkLine (line : String) : Except String Unit := do
  let parts := (line.splitOn " | ").map (·.trimAscii.toString)
  if parts.length != 4 then throw s!"bad parts count {parts.length}: {line}"
  let ps := parsePs parts[0]!
  let xs := segsOfPrices ps
  let (cRows, cL1, cBlks) := runTowerFull carryDef xs
  let (rRows, rL1, _) := runTowerFull regroupRule xs
  if fmtRows cRows != parts[1]! then
    throw s!"CARRY mismatch on {ps}: C++='{parts[1]!}' Lean='{fmtRows cRows}'"
  if fmtRows rRows != parts[2]! then
    throw s!"REGROUP mismatch on {ps}: C++='{parts[2]!}' Lean='{fmtRows rRows}'"
  let anyUpg := cBlks.any fun (i, j) => carryClass CarryNineParams.default xs [] i j == some 1
  let p2Blks := cBlks.filter fun (i, j) => isPath2Block xs i j
  let (hasP2, p2L, p2R, p2Cons) := match p2Blks with
    | [] => (false, (-1 : Int), (-1 : Int), false)
    | (i, j) :: _ => (true, Int.ofNat i, Int.ofNat j, hasConstructiveIn xs i j)
  let consAny := hasConstructiveIn xs 0 xs.length
  let gotMeta :=
    s!"{if cL1 then 1 else 0} {if rL1 then 1 else 0} {if hasP2 then 1 else 0} {p2L} {p2R} {if p2Cons then 1 else 0} {if consAny then 1 else 0} {if anyUpg then 1 else 0}"
  if gotMeta != parts[3]! then
    throw s!"META mismatch on {ps}: C++='{parts[3]!}' Lean='{gotMeta}'"
  pure ()

def main (args : List String) : IO Unit := do
  let content ← IO.FS.readFile args[0]!
  let lines := (content.trimAscii.toString.splitOn "\n").filter (· != "")
  let mut checked := 0
  for line in lines do
    match checkLine line with
    | .ok () => checked := checked + 1
    | .error err => throw <| IO.userError err
  IO.println s!"LEAN_ORACLE_OK: verified {checked} samples (carryDef + regroupRule towers, DeterministicBlocks, L1 seed, Path2, constructive, exact match)."
