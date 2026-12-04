import ChanExplore.Nine

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center ChanExplore.Nine

def runTowerRows (r : BlockRule.{0}) (xs : List (Seg Nat)) : Nat × List (List Nat) :=
  let rec go (k : Nat) (s : Stage Nat) (fuel : Nat) : Nat × List (List Nat) := Id.run do
    let mut cuts := [0]
    for _ in List.range (s.items.length + 1) do
      let past := cuts.reverse.tail
      let i := cuts.getLast!
      let es := r.ends k s.items past i
      if es.isEmpty then break
      match (es.filter (fun e => r.preferred k s.items past i e.1)).map Prod.fst with
      | [j] => cuts := cuts ++ [j]
      | _ => return (1, [])
    if cuts.length == 1 then
      let bad := (List.range s.items.length).any fun i => !(r.ends k s.items [] i).isEmpty
      return (if bad then 2 else 0, [])
    let raw := cuts.map (s.raw[·]!)
    let some (lc, up) := s.ascend .firstSegment raw | return (99, [])
    if !(DeterministicBlocks r k s.items lc) then return (98, [])
    match fuel with
    | 0 => return (97, [])
    | f + 1 =>
      let (why, rest) := go (k + 1) up f
      return (why, raw :: rest)
  go 0 ⟨xs, List.range (xs.length + 1)⟩ (xs.length + 1)

def fmtRows (rows : List (List Nat)) : String :=
  if rows.isEmpty then ""
  else " " ++ String.intercalate " " (rows.map fun row =>
    "[" ++ String.intercalate "," (row.map toString) ++ "]")

def optToInt : Option Nat → Int
  | none => -1
  | some n => Int.ofNat n

def checkLine (line : String) : Except String Unit := do
  let parts := (line.splitOn " | ").map (·.trimAscii.toString)
  if parts.length != 6 then throw s!"bad parts count {parts.length}: {line}"
  let psToks := parts[0]!.splitOn " "
  let ps := psToks.tail.map String.toNat!
  let xs := segsOfPrices ps
  let w9 := (Center.window? xs 0 9).isSome
  let lf := w9 && !Center.CanSeedCenter xs 6
  let isIII := Center.CanSeedCenter xs 0 && Center.CanSeedCenter xs 3 &&
               Center.CanSeedCenter xs 6 && triHullsOverlap xs 0 3 3 3 && !w9
  let k7A := if w9 then optToInt (upgradeLenHead? xs 0) else -1
  let k7B := if w9 then optToInt (upgradeLenOddInner? xs 0) else -1
  let k7C := if w9 then optToInt (upgradeLenOddHead? xs 0) else -1
  let gotMeta := s!"{if w9 then 1 else 0} {if lf then 1 else 0} {if isIII then 1 else 0} {k7A} {k7B} {k7C}"
  if gotMeta != parts[1]! then
    throw s!"META mismatch on {ps}: C++='{parts[1]!}' Lean='{gotMeta}'"
  let carry := carryNineRule CarryNineParams.default
  let rules : List (Nat × BlockRule.{0}) :=
    [(0, carry), (1, noCapRule), (2, sameLevelRule 1 carry), (3, sameLevelRule 1 noCapRule)]
  for (idx, r) in rules do
    let (why, rows) := runTowerRows r xs
    let gotTower := s!"{why} {rows.length}{fmtRows rows}"
    let expTower := parts[2 + idx]!
    if gotTower != expTower then
      throw s!"TOWER r={idx} mismatch on {ps}: C++='{expTower}' Lean='{gotTower}'"
  pure ()

def main (args : List String) : IO Unit := do
  let content ← IO.FS.readFile args[0]!
  let lines := (content.trimAscii.toString.splitOn "\n").filter (· != "")
  let mut checked := 0
  for line in lines do
    match checkLine line with
    | .ok () => checked := checked + 1
    | .error err => throw <| IO.userError err
  IO.println s!"LEAN_ORACLE_OK: verified {checked} samples (meta + K7 A/B/C + 4 rule towers, exact match)."
