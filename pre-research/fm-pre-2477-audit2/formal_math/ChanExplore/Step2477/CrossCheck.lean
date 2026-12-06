import ChanExplore.Step2477.StructureLaws

namespace ChanExplore.Step2477.CrossCheck

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Step2477

def polyNat (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    if h : a ≤ b then ⟨.up, ⟨a, b, h⟩, ⟨i, i + 1, by omega⟩⟩
    else ⟨.down, ⟨b, a, by omega⟩, ⟨i, i + 1, by omega⟩⟩

abbrev CandParam := ExpStartPolicy × ClosurePolicy × Bool

def candParams : List CandParam := [
  (.afterK, .current, false),
  (.fromStop, .current, false),
  (.z5SkipBreak, .current, false),
  (.afterK, .requireThird, false),
  (.afterK, .current, true),
  (.fromStop, .current, true),
  (.z5SkipBreak, .current, true)
]

def rCarryNineDef : BlockRule.{0} := carryNineRule CarryNineParams.default

def candWinnerFast (p : CandParam) (xs : List (Seg Nat)) (i : Nat) : Option Nat :=
  match firstSeedFrom xs i with
  | none => none
  | some seed => (firstOnlineBreakOrExpandCand? p.1 p.2.1 p.2.2 xs seed false).map Prod.fst

def winnerViaRule (r : BlockRule.{0}) (depth : Nat) (xs : List (Seg Nat)) (past : List Nat) (i : Nat) : Option Nat :=
  match Chan.Proofs.CanonicalTower.winners r depth xs past i with
  | [j] => some j
  | _ => none

def carryNineWinnerFast (xs : List (Seg Nat)) (i : Nat) : Option Nat :=
  let js := ((List.range (xs.length + 1)).drop (i + 3))
  let cls1 := js.find? (fun j => carryClass CarryNineParams.default xs [] i j == some 1)
  match cls1 with
  | some j => some j
  | none => js.find? (fun j => carryClass CarryNineParams.default xs [] i j == some 0)

def walkRowCand (p : CandParam) (xs : List (Seg Nat)) (fuel : Nat) (i : Nat) : List Nat :=
  match fuel with
  | 0 => [i]
  | fuel' + 1 =>
    match candWinnerFast p xs i with
    | none => [i]
    | some j => i :: walkRowCand p xs fuel' j

def walkRowC9 (xs : List (Seg Nat)) (fuel : Nat) (i : Nat) : List Nat :=
  match fuel with
  | 0 => [i]
  | fuel' + 1 =>
    match carryNineWinnerFast xs i with
    | none => [i]
    | some j => i :: walkRowC9 xs fuel' j

def coarsenLocal (xs : List (Seg Nat)) (cuts : List Nat) : List (Seg Nat) :=
  (cuts.zip cuts.tail).filterMap fun (i, j) => BlockRule.coarsen xs i j .firstSegment

def runTowerCuts (p : CandParam) (base : List (Seg Nat)) : Nat × Bool × List (List Nat) :=
  let rec go (depth : Nat) (xs : List (Seg Nat)) (rawMap : List Nat) (l1Seed : Bool) (acc : List (List Nat)) (fuel : Nat) :=
    match fuel with
    | 0 => (acc.length, l1Seed, acc.reverse)
    | fuel' + 1 =>
      let l1Seed' := if depth == 1 then (firstSeedFrom xs 0).isSome else l1Seed
      let cuts := walkRowCand p xs (xs.length + 1) 0
      if cuts.length < 2 then (acc.length, l1Seed', acc.reverse)
      else
        let rawCuts := cuts.map (fun idx => rawMap.getD idx 0)
        let nxt := coarsenLocal xs cuts
        go (depth + 1) nxt rawCuts l1Seed' (rawCuts :: acc) fuel'
  go 0 base (List.range (base.length + 1)) false [] 10

def etpFirstEnd (xs : List (Seg Nat)) (i : Nat) : Option Nat :=
  match firstSeedFrom xs i with
  | none => none
  | some seed =>
    ((List.range (xs.length + 1)).drop (seed + 3)).find? (fun j => earlyTimingPullback xs seed j)

def l1StageCand0 (base : List (Seg Nat)) : Option (List (Seg Nat)) :=
  let cuts := walkRowCand (.afterK, .current, false) base (base.length + 1) 0
  if cuts.length < 2 then none else some (coarsenLocal base cuts)

def l1StageC9 (base : List (Seg Nat)) : Option (List (Seg Nat)) :=
  let cuts := walkRowC9 base (base.length + 1) 0
  if cuts.length < 2 then none else some (coarsenLocal base cuts)

structure SampleSpec where
  sid : Nat
  prices : List Nat
  l0Etp : Option Nat
  l0C9 : Option Nat
  l1Etp : Option Nat
  l1C9 : Option Nat
  expected : List (Nat × Bool × List (List Nat))

def allSamples : List SampleSpec := [
  ⟨1, [1, 4, 1, 4, 1, 2, 0], none, none, none, none, [(0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, [])]⟩,
  ⟨2, [4, 5, 4, 5, 3, 4, 3, 5], none, none, none, none, [(0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, [])]⟩,
  ⟨3, [5, 2, 5, 1, 5, 2, 3, 2, 4], none, none, none, none, [(0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, [])]⟩,
  ⟨4, [0, 4, 1, 4, 1, 2, 1, 3, 0, 1], none, (some 9), none, none, [(0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, [])]⟩,
  ⟨5, [0, 5, 4, 5, 2, 3, 1, 4, 3, 5, 3], (some 7), (some 7), none, none, [(1, false, [[0,4]]), (1, false, [[0,4]]), (1, false, [[0,4]]), (1, false, [[0,4]]), (1, false, [[0,4]]), (1, false, [[0,4]]), (1, false, [[0,4]])]⟩,
  ⟨6, [1, 0, 5, 4, 5, 1, 4, 0, 5, 3, 5, 0], none, (some 10), none, none, [(0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, [])]⟩,
  ⟨7, [0, 5, 3, 4, 0, 3, 2, 3, 0, 2, 0, 1, 0], (some 11), (some 11), none, none, [(1, false, [[0,8]]), (1, false, [[0,8]]), (1, false, [[0,8]]), (1, false, [[0,8]]), (1, false, [[0,8]]), (1, false, [[0,8]]), (1, false, [[0,8]])]⟩,
  ⟨8, [2, 4, 1, 4, 3, 5, 1, 3, 2, 3, 0, 4, 0, 4], none, (some 9), none, none, [(0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, [])]⟩,
  ⟨9, [1, 4, 3, 4, 0, 1, 0, 3, 2, 5, 0, 2, 1, 3, 1], (some 7), (some 7), none, none, [(1, false, [[0,4]]), (1, false, [[0,4]]), (1, false, [[0,4]]), (1, false, [[0,4]]), (1, false, [[0,4]]), (1, false, [[0,4]]), (1, false, [[0,4]])]⟩,
  ⟨10, [5, 3, 4, 2, 4, 0, 3, 2, 3, 1, 5, 2, 4, 3, 5, 2], none, (some 9), none, none, [(0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, [])]⟩,
  ⟨11, [2, 5, 0, 2, 0, 4, 2], none, none, none, none, [(0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, [])]⟩,
  ⟨12, [0, 2, 1, 4, 0, 4, 1, 3], none, none, none, none, [(0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, []), (0, false, [])]⟩,
  ⟨13, [5, 1, 2, 1, 5, 3, 8, 6, 15, 5, 10, 9, 14, 11, 13, 5, 6, 5, 11, 7, 13, 10, 12, 9, 12, 10, 14, 12, 14, 1, 6, 0, 13, 3, 5, 1, 7, 2, 9, 4, 12, 10, 15, 2, 8, 1, 6, 4, 14, 10, 13, 11, 15, 9, 13, 10, 15, 3, 4, 2, 6, 3, 13, 9, 12, 2, 11, 5, 7, 2, 3, 1, 7, 1], (some 8), (some 8), none, none, [(1, true, [[0,4,10,15]]), (1, true, [[0,4,10,15]]), (1, true, [[0,4,10,15]]), (1, true, [[0,4,10,15]]), (1, true, [[0,4,10,15]]), (1, true, [[0,4,10,15]]), (1, true, [[0,4,10,15]])]⟩,
  ⟨14, [12, 1, 6, 4, 7, 3, 11, 8, 14, 4, 9, 3, 6, 4, 14, 4, 13, 2, 14, 1, 8, 5, 15, 12, 14, 5, 11, 1, 12, 3, 8, 3, 5, 0, 13, 8, 9, 6, 12, 0, 1, 0, 6, 0, 2, 1, 12, 7, 13, 0, 2, 1, 10, 5, 10, 0, 9, 1, 10, 9, 12, 7, 14, 1, 11, 6, 15, 7, 15, 9, 10, 7, 9, 7, 9], (some 9), (some 9), none, none, [(1, true, [[0,6,11,22]]), (1, true, [[0,6,11,22]]), (1, true, [[0,6,11,22]]), (1, true, [[0,6,11,22]]), (1, true, [[0,6,11,22]]), (1, true, [[0,6,11,22]]), (1, true, [[0,6,11,22]])]⟩,
  ⟨15, [4, 7, 2, 12, 2, 14, 8, 15, 2, 4, 1, 4, 1, 6, 3, 14, 11, 15, 4, 8, 2, 8, 4, 5, 4, 8, 5, 6, 5, 6, 0, 3, 2, 6, 3, 15, 4, 12, 1, 7, 0, 8, 2, 4, 1, 3, 2, 15, 10, 15, 4, 9, 5, 9, 8, 12, 6, 12, 6, 15, 1, 13, 8, 12, 1, 15, 10, 13, 2, 6, 4, 13, 12, 14, 4, 6], (some 8), (some 8), none, none, [(1, false, [[0,5]]), (1, false, [[0,5]]), (1, false, [[0,5]]), (1, false, [[0,5]]), (1, false, [[0,5]]), (1, false, [[0,5]]), (1, false, [[0,5]])]⟩,
  ⟨16, [9, 13, 9, 10, 8, 12, 4, 15, 2, 5, 0, 11, 5, 9, 2, 8, 7, 13, 6, 7, 4, 6, 1, 3, 1, 4, 2, 3, 1, 11, 9, 13, 5, 12, 10, 14, 9, 13, 0, 10, 1, 13, 3, 14, 8, 11, 10, 15, 0, 5, 0, 5, 0, 7, 6, 12, 2, 12, 0, 7, 0, 13, 5, 14, 1, 2, 0, 15, 4, 14, 7, 10, 0, 14, 13, 15, 14, 15, 5, 8, 5], (some 11), (some 11), none, none, [(1, true, [[0,8,15,20,29,48,53,64]]), (1, true, [[0,8,15,20,29,48,53,64]]), (1, true, [[0,8,15,20,29,48,53,64]]), (1, true, [[0,8,15,20,29,48,53,64]]), (1, true, [[0,8,15,20,29,48,53,64]]), (1, true, [[0,8,15,20,29,48,53,64]]), (1, true, [[0,8,15,20,29,48,53,64]])]⟩,
  ⟨17, [9, 4, 8, 5, 15, 12, 14, 11, 14, 2, 12, 3, 15, 11, 12, 5, 13, 12, 13, 3, 9, 4, 14, 9, 14, 9, 12, 3, 10, 2, 5, 0, 3, 2, 11, 0, 12, 11, 12, 11, 13, 1, 11, 8, 10, 5, 14, 0, 8, 2, 13, 11, 15, 5, 9, 1, 3, 2, 15, 3, 11, 8, 12, 3, 13, 12, 15, 14, 15, 14, 15, 14, 15, 11, 14, 4, 14, 8, 11, 3, 9, 3, 12], (some 9), (some 9), none, none, [(1, true, [[0,4,19,31,36,43,50]]), (1, true, [[0,4,19,31,36,43,50]]), (1, true, [[0,4,19,31,36,43,50]]), (1, true, [[0,4,19,31,36,43,50]]), (1, true, [[0,4,19,31,36,43,50]]), (1, true, [[0,4,19,31,36,43,50]]), (1, true, [[0,4,19,31,36,43,50]])]⟩,
  ⟨18, [0, 7, 2, 12, 3, 9, 1, 6, 2, 11, 10, 14, 4, 13, 11, 13, 7, 15, 10, 11, 7, 11, 1, 13, 11, 12, 10, 11, 3, 12, 8, 15, 8, 11, 10, 13, 5, 15, 7, 11, 4, 13, 7, 10, 1, 11, 0, 15, 13, 15, 13, 14, 4, 5, 4, 13, 6, 11, 5, 8, 3, 4, 3, 6, 1, 3, 2, 9, 8, 13, 3, 12, 1, 5, 1, 13, 6, 13, 10, 12, 3, 5, 2, 8], (some 12), (some 9), none, none, [(1, true, [[0,9,47,52]]), (1, true, [[0,9,47,52]]), (1, true, [[0,9,47,52]]), (1, true, [[0,9,47,52]]), (1, true, [[0,9,47,52]]), (1, true, [[0,9,47,52]]), (1, true, [[0,9,47,52]])]⟩,
  ⟨19, [7, 13, 10, 15, 4, 6, 3, 7, 4, 6, 2, 3, 0, 9, 3, 10, 9, 13, 10, 11, 10, 12, 11, 14, 3, 11, 1, 13, 10, 13, 9, 15, 9, 15, 1, 13, 8, 11, 3, 10, 7, 10, 3, 7, 1, 8, 0, 9, 0, 1, 0, 13, 12, 14, 12, 14, 11, 15, 11, 15, 13, 15, 4, 10, 4, 8, 5, 6, 4, 11, 0, 6, 1, 5, 1, 5, 2, 8, 2, 12, 4, 15, 14, 15, 7, 10, 2, 14, 13, 14, 3, 8, 2, 12, 8, 15, 10], (some 7), (some 7), none, (some 3), [(1, true, [[0,4,10,15,21,38,48]]), (2, true, [[0,4,10,15,21,38,48],[0,15]]), (1, true, [[0,4,10,15,21,38,48]]), (1, true, [[0,4,10,15,21,38,48]]), (1, true, [[0,4,10,15,21,38,48]]), (2, true, [[0,4,10,15,21,38,48],[0,15]]), (1, true, [[0,4,10,15,21,38,48]])]⟩,
  ⟨20, [7, 3, 8, 2, 4, 1, 13, 6, 10, 6, 9, 4, 5, 0, 2, 0, 1, 0, 4, 2, 7, 4, 6, 5, 15, 5, 15, 14, 15, 5, 15, 9, 13, 8, 13, 1, 5, 2, 10, 9, 10, 5, 15, 7, 9, 2, 8, 1, 3, 1, 15, 0, 14, 10, 14, 1, 11, 10, 12, 8, 13, 8, 14, 5, 8, 0, 14, 11, 15, 5, 7, 0, 15, 12, 15, 14, 15, 7, 13, 7, 13, 0, 1, 0, 6, 0, 2, 1, 9, 6, 9, 4, 5, 2, 15, 8, 12, 4, 12, 4, 12, 3, 10, 8, 9, 7, 8, 5, 6, 3, 11, 10, 13, 3, 11, 7], none, (some 9), none, (some 3), [(1, true, [[0,13,18,22,26,31,35]]), (2, true, [[0,13,18,22,26,31,35],[0,22]]), (1, true, [[0,13,18,22,26,31,35]]), (1, true, [[0,13,18,22,26,31,35]]), (1, true, [[0,13,18,22,26,31,35]]), (2, true, [[0,13,18,22,26,31,35],[0,22]]), (1, true, [[0,13,18,22,26,31,35]])]⟩,
  ⟨21, [15, 4, 5, 0, 4, 3, 8, 5, 7, 0, 2, 0, 4, 1, 4, 0, 10, 3, 8, 4, 12, 11, 15, 12, 14, 13, 14, 11, 14, 5, 11, 5, 10, 3, 6, 4, 12, 2, 10, 7, 15, 1, 2, 0, 6, 3, 4, 1, 8, 2, 3, 2, 13, 3, 14, 12, 14, 1, 12, 2, 13, 4, 13, 12, 13], (some 12), (some 9), none, (some 3), [(1, true, [[0,9,16,20,24,29,41]]), (2, true, [[0,9,16,20,24,29,41],[0,20]]), (1, true, [[0,9,16,20,24,29,41]]), (1, true, [[0,9,16,20,24,29,41]]), (1, true, [[0,9,16,20,24,29,41]]), (2, true, [[0,9,16,20,24,29,41],[0,20]]), (1, true, [[0,9,16,20,24,29,41]])]⟩,
  ⟨22, [10, 8, 11, 10, 13, 0, 13, 10, 11, 2, 4, 2, 4, 1, 8, 6, 8, 3, 11, 9, 15, 10, 15, 14, 15, 6, 14, 2, 8, 1, 11, 6, 10, 5, 7, 4, 13, 1, 2, 1, 7, 3, 14, 12, 13, 10, 13, 4, 15, 9, 12, 3, 12, 9, 10, 7, 12, 8, 13, 0, 14, 13, 14, 6, 8, 6, 9, 5, 12, 4, 10, 8, 9, 1, 6], (some 12), (some 9), none, (some 3), [(1, true, [[0,9,14,18,22,27,42,53,60]]), (2, true, [[0,9,14,18,22,27,42,53,60],[0,18]]), (1, true, [[0,9,14,18,22,27,42,53,60]]), (1, true, [[0,9,14,18,22,27,42,53,60]]), (1, true, [[0,9,14,18,22,27,42,53,60]]), (2, true, [[0,9,14,18,22,27,42,53,60],[0,18]]), (1, true, [[0,9,14,18,22,27,42,53,60]])]⟩,
  ⟨23, [15, 1, 15, 7, 13, 12, 15, 7, 15, 4, 13, 7, 13, 10, 13, 10, 15, 4, 7, 4, 15, 9, 13, 7, 13, 3, 12, 7, 10, 0, 7, 0, 1, 0, 2, 0, 4, 2, 11, 3, 15, 0, 6, 5, 14, 6, 14, 5, 6, 5, 12, 11, 12, 2, 14, 3, 14, 3, 8, 7, 15, 1, 11, 6, 9, 1, 5, 1, 7, 3], none, (some 9), none, (some 3), [(1, true, [[0,31,36,42,50,57,65]]), (2, true, [[0,31,36,42,50,57,65],[0,42]]), (1, true, [[0,31,36,42,50,57,65]]), (1, true, [[0,31,36,42,50,57,65]]), (1, true, [[0,31,36,42,50,57,65]]), (2, true, [[0,31,36,42,50,57,65],[0,42]]), (1, true, [[0,31,36,42,50,57,65]])]⟩,
  ⟨24, [7, 15, 5, 11, 7, 9, 5, 10, 1, 10, 6, 8, 4, 6, 3, 6, 3, 4, 3, 4, 1, 6, 0, 2, 1, 9, 1, 12, 9, 14, 9, 12, 8, 15, 14, 15, 11, 14, 7, 14, 10, 12, 11, 15, 3, 7, 6, 13, 9, 10, 0, 9, 6, 8, 3, 15, 3, 9, 4, 10, 8, 15, 4, 7, 0, 12, 2, 6, 5, 15, 7, 13, 12, 13, 7, 12, 7, 10, 5, 6, 2, 9, 4, 13, 7, 8], none, (some 9), none, (some 3), [(1, true, [[0,12,22,27,33,40,44]]), (2, true, [[0,12,22,27,33,40,44],[0,27]]), (1, true, [[0,12,22,27,33,40,44]]), (1, true, [[0,12,22,27,33,40,44]]), (1, true, [[0,12,22,27,33,40,44]]), (2, true, [[0,12,22,27,33,40,44],[0,27]]), (1, true, [[0,12,22,27,33,40,44]])]⟩,
  ⟨25, [4, 0, 11, 10, 12, 5, 10, 9, 13, 0, 2, 1, 4, 1, 7, 3, 13, 1, 14, 7, 10, 4, 5, 2, 7, 4, 9, 7, 11, 4, 6, 0, 12, 1, 7, 2, 3, 2, 4, 3, 8, 6, 10, 8, 9, 8, 13, 11, 14, 5, 15, 10, 14, 1, 13, 11, 13, 8, 15, 9, 15, 7, 11, 9, 11, 6, 7, 6, 9, 4, 8, 1, 12, 0, 7, 2, 15, 10, 12, 0, 12, 10, 13, 8, 10, 2, 8, 0, 10, 5, 11, 8, 10, 8, 13, 7, 11, 3, 14, 3, 6, 1, 12, 8, 10, 3, 8, 1, 7, 4, 7, 2, 15, 8, 11, 2], (some 12), (some 12), none, (some 3), [(1, true, [[0,9,14,42,46,65,76,85]]), (2, true, [[0,9,14,42,46,65,76,85],[0,42]]), (1, true, [[0,9,14,42,46,65,76,85]]), (1, true, [[0,9,14,42,46,65,76,85]]), (1, true, [[0,9,14,42,46,65,76,85]]), (2, true, [[0,9,14,42,46,65,76,85],[0,42]]), (1, true, [[0,9,14,42,46,65,76,85]])]⟩,
  ⟨26, [5, 4, 15, 4, 15, 10, 15, 11, 14, 8, 10, 9, 12, 7, 10, 5, 14, 7, 9, 0, 10, 1, 14, 8, 13, 10, 12, 8, 14, 4, 5, 3, 4, 1, 3, 2, 4, 3, 15, 11, 14, 3, 14, 9, 11, 5, 14, 2, 14, 6, 15, 5, 15, 14, 15, 5, 10, 4, 15, 2, 12, 10, 14, 13, 14, 0, 1], (some 7), (some 7), none, (some 3), [(1, true, [[0,4,9,29,33,38,55,62]]), (2, true, [[0,4,9,29,33,38,55,62],[0,29]]), (1, true, [[0,4,9,29,33,38,55,62]]), (1, true, [[0,4,9,29,33,38,55,62]]), (1, true, [[0,4,9,29,33,38,55,62]]), (2, true, [[0,4,9,29,33,38,55,62],[0,29]]), (1, true, [[0,4,9,29,33,38,55,62]])]⟩,
  ⟨27, [10, 9, 10, 4, 15, 14, 15, 12, 14, 10, 13, 4, 9, 7, 14, 2, 8, 5, 9, 4, 6, 2, 6, 4, 5, 2, 5, 0, 3, 0, 12, 0, 14, 5, 8, 5, 11, 1, 3, 2, 9, 2, 13, 11, 15, 3, 6, 4, 14, 6, 8, 2, 5, 3, 14, 3, 12, 7, 15, 11, 14, 6, 12, 0, 15, 11, 15, 0, 11, 10, 13, 11, 15, 2, 6, 4, 10, 6, 10, 5, 11], (some 9), (some 9), none, (some 3), [(1, true, [[0,4,9,19,27,32,37,42]]), (2, true, [[0,4,9,19,27,32,37,42],[0,19]]), (1, true, [[0,4,9,19,27,32,37,42]]), (1, true, [[0,4,9,19,27,32,37,42]]), (1, true, [[0,4,9,19,27,32,37,42]]), (2, true, [[0,4,9,19,27,32,37,42],[0,19]]), (1, true, [[0,4,9,19,27,32,37,42]])]⟩,
  ⟨28, [7, 4, 10, 4, 14, 0, 11, 1, 15, 13, 15, 12, 15, 10, 12, 7, 9, 8, 15, 1, 12, 8, 10, 8, 9, 5, 11, 6, 7, 2, 6, 0, 6, 2, 5, 3, 8, 5, 15, 0, 1, 0, 1, 0, 14, 4, 13, 6, 14, 4, 6, 5, 11, 7, 15, 6, 12, 11, 13, 7, 10, 7, 9, 5, 12, 4, 8, 0, 9, 2, 11, 1, 13, 0, 6, 5, 13, 0, 1, 0, 6, 1, 3, 2, 5, 4, 7, 3, 13, 9, 10, 5, 8, 1, 3, 2, 15, 13, 14, 5, 10, 4, 10, 3, 12, 7, 8, 4, 5, 3, 12], (some 11), (some 11), none, (some 3), [(1, true, [[0,8,13,27,33,39,44,77,82,88]]), (2, true, [[0,8,13,27,33,39,44,77,82,88],[0,27]]), (1, true, [[0,8,13,27,33,39,44,77,82,88]]), (1, true, [[0,8,13,27,33,39,44,77,82,88]]), (1, true, [[0,8,13,27,33,39,44,77,82,88]]), (2, true, [[0,8,13,27,33,39,44,77,82,88],[0,27]]), (1, true, [[0,8,13,27,33,39,44,77,82,88]])]⟩,
  ⟨29, [2, 11, 10, 12, 7, 15, 14, 15, 13, 14, 9, 13, 7, 10, 8, 12, 3, 8, 6, 7, 2, 4, 1, 5, 3, 7, 0, 13, 7, 10, 8, 10, 7, 11, 7, 15, 10, 13, 2, 9, 5, 11, 9, 14, 2, 7, 2, 11, 9, 13, 9, 15, 11, 12, 8, 10, 5, 13, 10, 13, 12, 13, 1, 9, 5, 12, 0, 5, 4, 5, 0, 13, 3, 6, 1, 9, 5, 8, 2, 11, 1, 2, 1, 2, 0, 15, 0, 7, 5, 7, 0, 10, 8], (some 8), (some 8), none, (some 3), [(1, true, [[0,5,10,16,20,27,44]]), (2, true, [[0,5,10,16,20,27,44],[0,16]]), (1, true, [[0,5,10,16,20,27,44]]), (1, true, [[0,5,10,16,20,27,44]]), (1, true, [[0,5,10,16,20,27,44]]), (2, true, [[0,5,10,16,20,27,44],[0,16]]), (1, true, [[0,5,10,16,20,27,44]])]⟩,
  ⟨30, [2, 0, 3, 2, 4, 3, 8, 7, 8, 2, 3, 1, 10, 3, 8, 6, 12, 8, 10, 7, 13, 12, 13, 4, 12, 2, 8, 2, 12, 7, 8, 2, 12, 2, 3, 0, 10, 1, 7, 6, 13, 1, 10, 4, 8, 4, 9, 3, 6, 3, 11, 6, 14, 3, 15, 13, 14, 5, 13, 3, 10, 6, 7, 1, 2, 0, 11, 9, 12, 3, 9, 2, 8, 5, 14, 9, 11, 8, 11, 6, 15, 10, 14, 2, 10, 1, 6, 2, 3], (some 8), (some 8), none, (some 3), [(1, true, [[0,4,9,14,20,25,54,59,63]]), (2, true, [[0,4,9,14,20,25,54,59,63],[0,14]]), (1, true, [[0,4,9,14,20,25,54,59,63]]), (1, true, [[0,4,9,14,20,25,54,59,63]]), (1, true, [[0,4,9,14,20,25,54,59,63]]), (2, true, [[0,4,9,14,20,25,54,59,63],[0,14]]), (1, true, [[0,4,9,14,20,25,54,59,63]])]⟩,
  ⟨31, [6, 5, 11, 6, 8, 0, 1, 0, 1, 0, 2, 1, 4, 2, 15, 2, 5, 1, 12, 9, 12, 11, 15, 13, 14, 9, 14, 11, 14, 10, 14, 12, 13, 8, 10, 8, 10, 7, 15, 2, 11, 3, 6, 5, 6, 1, 10, 0, 3, 1, 2, 0, 10, 0, 7, 3, 6, 5, 10, 4, 5, 3, 11, 7, 11, 6, 10, 7, 10, 9, 13, 5, 6, 0, 15, 11, 12, 0, 8, 7, 11, 6, 7, 2], (some 8), (some 8), none, (some 3), [(2, true, [[0,5,12,18,22,33,41,47,54,62,71],[0,18]]), (2, true, [[0,5,12,18,22,33,41,47,54,62,71],[0,18]]), (2, true, [[0,5,12,18,22,33,41,47,54,62,71],[0,18]]), (1, true, [[0,5,12,18,22,33,41,47,54,62,71]]), (2, true, [[0,5,12,18,22,33,41,47,54,62,71],[0,18]]), (2, true, [[0,5,12,18,22,33,41,47,54,62,71],[0,18]]), (2, true, [[0,5,12,18,22,33,41,47,54,62,71],[0,18]])]⟩,
  ⟨32, [3, 7, 5, 9, 7, 12, 1, 15, 0, 7, 4, 6, 4, 8, 2, 3, 0, 6, 0, 5, 4, 11, 5, 7, 4, 12, 10, 11, 9, 14, 7, 14, 13, 14, 12, 15, 0, 1, 0, 7, 1, 3, 2, 6, 3, 6, 3, 7, 0, 1, 0, 6, 3, 6, 4, 10, 6, 11, 1, 8, 7, 12, 1, 7, 3, 5, 4, 11, 7, 8, 6, 11, 9, 13, 4, 14], none, (some 9), none, (some 3), [(1, true, [[0,14,19,25,31,36,41,48]]), (2, true, [[0,14,19,25,31,36,41,48],[0,25]]), (1, true, [[0,14,19,25,31,36,41,48]]), (1, true, [[0,14,19,25,31,36,41,48]]), (1, true, [[0,14,19,25,31,36,41,48]]), (2, true, [[0,14,19,25,31,36,41,48],[0,25]]), (1, true, [[0,14,19,25,31,36,41,48]])]⟩,
  ⟨33, [0, 1, 0, 3, 0, 6, 0, 4, 2, 14, 6, 14, 9, 12, 1, 12, 8, 10, 9, 12, 1, 12, 8, 15, 3, 5, 4, 9, 5, 13, 2, 11, 5, 15, 1, 6, 2, 10, 5, 14, 1, 13, 2, 12, 2, 6, 3, 15, 1, 9, 8, 9, 7, 14, 10, 12, 4, 13, 6, 10, 4, 7, 0, 2, 1, 12, 1, 10, 3, 10, 8, 10, 4, 13, 3, 8, 3, 13, 6, 13, 1, 4, 3, 15, 1, 6, 5, 9, 7], (some 11), (some 11), none, (some 3), [(1, true, [[0,7,24,49,53,60,67,80,85]]), (2, true, [[0,7,24,49,53,60,67,80,85],[0,49]]), (1, true, [[0,7,24,49,53,60,67,80,85]]), (1, true, [[0,7,24,49,53,60,67,80,85]]), (1, true, [[0,7,24,49,53,60,67,80,85]]), (2, true, [[0,7,24,49,53,60,67,80,85],[0,49]]), (1, true, [[0,7,24,49,53,60,67,80,85]])]⟩,
  ⟨34, [5, 12, 6, 7, 6, 8, 4, 11, 5, 10, 5, 10, 2, 7, 1, 11, 7, 14, 3, 14, 12, 15, 12, 14, 9, 13, 9, 11, 7, 10, 4, 9, 6, 7, 1, 6, 1, 3, 2, 3, 1, 11, 2, 12, 7, 8, 7, 8, 5, 14, 3, 4, 1, 7, 6, 7, 3, 13, 6, 7, 0, 8, 5, 15, 4, 15, 8, 10, 9, 12, 10, 13, 4, 7, 4, 14, 3, 11, 7, 15, 5, 8, 6, 14, 0, 10, 8, 12, 0, 4, 2, 3, 0], none, (some 9), none, (some 3), [(1, true, [[0,19,26,32,36,43,50]]), (2, true, [[0,19,26,32,36,43,50],[0,32]]), (1, true, [[0,19,26,32,36,43,50]]), (1, true, [[0,19,26,32,36,43,50]]), (1, true, [[0,19,26,32,36,43,50]]), (2, true, [[0,19,26,32,36,43,50],[0,32]]), (1, true, [[0,19,26,32,36,43,50]])]⟩,
  ⟨35, [1, 0, 2, 1, 5, 2, 15, 10, 14, 5, 15, 11, 14, 8, 12, 1, 11, 6, 11, 2, 3, 2, 8, 1, 8, 6, 13, 8, 12, 10, 11, 8, 13, 10, 15, 12, 15, 14, 15, 10, 14, 13, 15, 2, 4, 3, 8, 1, 8, 4, 9, 8, 13, 8, 12, 4, 10, 0, 9, 6, 14, 2, 13, 8, 10, 6, 12, 11, 13, 10, 13, 2, 8, 6, 7, 6, 7, 2, 7, 3, 13, 10, 11, 8, 15, 10, 15, 10, 12, 9, 15, 11, 14, 6, 13, 4, 9, 6, 13, 1, 5, 2, 4, 2, 15, 5, 15, 7, 8, 6, 12, 1, 2, 1, 8, 4, 15, 7, 15, 12, 15], (some 8), (some 8), none, (some 3), [(2, true, [[0,4,19,24,28,34,43,50,66,71,80,95,99,104,111],[0,24]]), (2, true, [[0,4,19,24,28,34,43,50,66,71,80,95,99,104,111],[0,24]]), (2, true, [[0,4,19,24,28,34,43,50,66,71,80,95,99,104,111],[0,24]]), (1, true, [[0,4,19,24,28,34,43,50,66,71,80,95,99,104,111]]), (2, true, [[0,4,19,24,28,34,43,50,66,71,80,95,99,104,111],[0,24]]), (2, true, [[0,4,19,24,28,34,43,50,66,71,80,95,99,104,111],[0,24]]), (2, true, [[0,4,19,24,28,34,43,50,66,71,80,95,99,104,111],[0,24]])]⟩,
  ⟨36, [1, 8, 1, 13, 1, 14, 0, 5, 4, 7, 3, 4, 2, 15, 7, 10, 3, 14, 6, 15, 1, 9, 3, 11, 3, 15, 5, 11, 1, 8, 1, 10, 8, 12, 0, 8, 1, 9, 7, 9, 5, 9, 6, 12, 8, 15, 13, 15, 9, 13, 9, 12, 10, 15, 3, 15, 9, 12, 6, 13, 0, 12, 11, 12, 5, 6, 1, 7, 1, 2, 1, 15, 0, 14, 5, 6, 0, 10, 9, 11, 2, 6, 2, 10, 2, 5, 1, 5, 4, 5, 4, 8, 1, 14, 5, 9, 7, 15, 0, 5, 4, 15, 13, 14, 7], none, (some 9), none, (some 3), [(1, true, [[0,45,50,64,68,73,77]]), (2, true, [[0,45,50,64,68,73,77],[0,64]]), (1, true, [[0,45,50,64,68,73,77]]), (1, true, [[0,45,50,64,68,73,77]]), (1, true, [[0,45,50,64,68,73,77]]), (2, true, [[0,45,50,64,68,73,77],[0,64]]), (1, true, [[0,45,50,64,68,73,77]])]⟩,
  ⟨37, [13, 12, 15, 13, 14, 8, 9, 3, 7, 6, 10, 0, 7, 5, 10, 8, 14, 12, 14, 0, 5, 3, 7, 1, 2, 0, 4, 1, 15, 5, 15, 11, 13, 11, 14, 0, 5, 0, 1, 0, 7, 4, 15, 3, 8, 6, 9, 4, 6, 1, 2, 1, 4, 2, 14, 4, 14, 6, 13, 3, 8, 6, 11, 8, 9, 5, 9, 0, 4, 2, 3, 2, 15, 8, 10, 1, 5, 0, 11, 5, 15, 7, 9, 4, 10, 0, 12, 0], (some 9), (some 9), none, (some 3), [(2, true, [[0,5,14,19,23,28,35,40,49,54,67,72],[0,19]]), (2, true, [[0,5,14,19,23,28,35,40,49,54,67,72],[0,19]]), (2, true, [[0,5,14,19,23,28,35,40,49,54,67,72],[0,19]]), (1, true, [[0,5,14,19,23,28,35,40,49,54,67,72]]), (2, true, [[0,5,14,19,23,28,35,40,49,54,67,72],[0,19]]), (2, true, [[0,5,14,19,23,28,35,40,49,54,67,72],[0,19]]), (2, true, [[0,5,14,19,23,28,35,40,49,54,67,72],[0,19]])]⟩,
  ⟨38, [14, 15, 13, 14, 13, 15, 12, 13, 10, 12, 0, 12, 2, 10, 9, 11, 8, 15, 7, 12, 6, 8, 2, 11, 0, 1, 0, 7, 1, 5, 2, 12, 5, 8, 2, 10, 4, 5, 2, 15, 14, 15, 14, 15, 14, 15, 1, 3, 1, 2, 0, 2, 1, 12, 11, 12, 8, 15, 8, 13, 9, 10, 0, 1, 0, 2, 0, 1, 0, 11, 8, 11, 3, 12, 5, 14, 6, 10, 6, 11, 8, 13, 9, 13, 1, 13, 8, 9, 3, 7, 1, 11, 8, 11, 4, 12, 4, 11, 4, 9, 7, 14, 4, 6, 3, 12, 8, 13, 1, 12], (some 9), (some 9), none, (some 3), [(2, true, [[0,6,12,20,24,29,39,46,53,60,69,88],[0,20,53]]), (2, true, [[0,6,12,20,24,29,39,46,53,60,69,88],[0,20,53]]), (2, true, [[0,6,12,20,24,29,39,46,53,60,69,88],[0,20,53]]), (1, true, [[0,6,12,20,24,29,39,46,53,60,69,88]]), (2, true, [[0,6,12,20,24,29,39,46,53,60,69,88],[0,20,53]]), (2, true, [[0,6,12,20,24,29,39,46,53,60,69,88],[0,20,53]]), (2, true, [[0,6,12,20,24,29,39,46,53,60,69,88],[0,20,53]])]⟩
]

def btcSegs : List (Seg Nat) := [
  ⟨.up, ⟨110, 177, by decide⟩, ⟨0, 1, by decide⟩⟩,
  ⟨.down, ⟨164, 194, by decide⟩, ⟨1, 2, by decide⟩⟩,
  ⟨.up, ⟨187, 194, by decide⟩, ⟨2, 3, by decide⟩⟩,
  ⟨.down, ⟨107, 193, by decide⟩, ⟨3, 4, by decide⟩⟩,
  ⟨.up, ⟨107, 161, by decide⟩, ⟨4, 5, by decide⟩⟩,
  ⟨.down, ⟨84, 172, by decide⟩, ⟨5, 6, by decide⟩⟩,
  ⟨.up, ⟨60, 163, by decide⟩, ⟨6, 7, by decide⟩⟩,
  ⟨.down, ⟨98, 147, by decide⟩, ⟨7, 8, by decide⟩⟩,
  ⟨.up, ⟨102, 143, by decide⟩, ⟨8, 9, by decide⟩⟩,
  ⟨.down, ⟨91, 175, by decide⟩, ⟨9, 10, by decide⟩⟩,
  ⟨.up, ⟨82, 126, by decide⟩, ⟨10, 11, by decide⟩⟩,
  ⟨.down, ⟨22, 118, by decide⟩, ⟨11, 12, by decide⟩⟩,
  ⟨.up, ⟨12, 62, by decide⟩, ⟨12, 13, by decide⟩⟩,
  ⟨.down, ⟨10, 78, by decide⟩, ⟨13, 14, by decide⟩⟩,
  ⟨.up, ⟨3, 44, by decide⟩, ⟨14, 15, by decide⟩⟩,
  ⟨.down, ⟨21, 44, by decide⟩, ⟨15, 16, by decide⟩⟩,
  ⟨.up, ⟨16, 65, by decide⟩, ⟨16, 17, by decide⟩⟩,
  ⟨.down, ⟨28, 65, by decide⟩, ⟨17, 18, by decide⟩⟩,
  ⟨.up, ⟨28, 64, by decide⟩, ⟨18, 19, by decide⟩⟩,
  ⟨.down, ⟨24, 88, by decide⟩, ⟨19, 20, by decide⟩⟩,
  ⟨.up, ⟨36, 66, by decide⟩, ⟨20, 21, by decide⟩⟩,
  ⟨.down, ⟨45, 79, by decide⟩, ⟨21, 22, by decide⟩⟩,
  ⟨.up, ⟨52, 71, by decide⟩, ⟨22, 23, by decide⟩⟩,
  ⟨.down, ⟨35, 73, by decide⟩, ⟨23, 24, by decide⟩⟩,
  ⟨.up, ⟨35, 53, by decide⟩, ⟨24, 25, by decide⟩⟩,
  ⟨.down, ⟨26, 51, by decide⟩, ⟨25, 26, by decide⟩⟩,
  ⟨.up, ⟨16, 46, by decide⟩, ⟨26, 27, by decide⟩⟩,
  ⟨.down, ⟨20, 42, by decide⟩, ⟨27, 28, by decide⟩⟩,
  ⟨.up, ⟨7, 23, by decide⟩, ⟨28, 29, by decide⟩⟩,
  ⟨.down, ⟨8, 27, by decide⟩, ⟨29, 30, by decide⟩⟩,
  ⟨.up, ⟨1, 38, by decide⟩, ⟨30, 31, by decide⟩⟩,
  ⟨.down, ⟨0, 18, by decide⟩, ⟨31, 32, by decide⟩⟩,
  ⟨.up, ⟨2, 9, by decide⟩, ⟨32, 33, by decide⟩⟩,
  ⟨.down, ⟨4, 9, by decide⟩, ⟨33, 34, by decide⟩⟩,
  ⟨.up, ⟨5, 19, by decide⟩, ⟨34, 35, by decide⟩⟩,
  ⟨.down, ⟨11, 47, by decide⟩, ⟨35, 36, by decide⟩⟩,
  ⟨.up, ⟨14, 34, by decide⟩, ⟨36, 37, by decide⟩⟩,
  ⟨.down, ⟨13, 30, by decide⟩, ⟨37, 38, by decide⟩⟩,
  ⟨.up, ⟨13, 57, by decide⟩, ⟨38, 39, by decide⟩⟩,
  ⟨.down, ⟨31, 57, by decide⟩, ⟨39, 40, by decide⟩⟩,
  ⟨.up, ⟨31, 56, by decide⟩, ⟨40, 41, by decide⟩⟩,
  ⟨.down, ⟨33, 56, by decide⟩, ⟨41, 42, by decide⟩⟩,
  ⟨.up, ⟨25, 48, by decide⟩, ⟨42, 43, by decide⟩⟩,
  ⟨.down, ⟨32, 100, by decide⟩, ⟨43, 44, by decide⟩⟩,
  ⟨.up, ⟨74, 112, by decide⟩, ⟨44, 45, by decide⟩⟩,
  ⟨.down, ⟨69, 112, by decide⟩, ⟨45, 46, by decide⟩⟩,
  ⟨.up, ⟨69, 89, by decide⟩, ⟨46, 47, by decide⟩⟩,
  ⟨.down, ⟨39, 108, by decide⟩, ⟨47, 48, by decide⟩⟩,
  ⟨.up, ⟨37, 77, by decide⟩, ⟨48, 49, by decide⟩⟩,
  ⟨.down, ⟨49, 72, by decide⟩, ⟨49, 50, by decide⟩⟩,
  ⟨.up, ⟨50, 85, by decide⟩, ⟨50, 51, by decide⟩⟩,
  ⟨.down, ⟨41, 85, by decide⟩, ⟨51, 52, by decide⟩⟩,
  ⟨.up, ⟨41, 75, by decide⟩, ⟨52, 53, by decide⟩⟩,
  ⟨.down, ⟨58, 75, by decide⟩, ⟨53, 54, by decide⟩⟩,
  ⟨.up, ⟨59, 94, by decide⟩, ⟨54, 55, by decide⟩⟩,
  ⟨.down, ⟨61, 105, by decide⟩, ⟨55, 56, by decide⟩⟩,
  ⟨.up, ⟨61, 104, by decide⟩, ⟨56, 57, by decide⟩⟩,
  ⟨.down, ⟨83, 104, by decide⟩, ⟨57, 58, by decide⟩⟩,
  ⟨.up, ⟨76, 103, by decide⟩, ⟨58, 59, by decide⟩⟩,
  ⟨.down, ⟨81, 103, by decide⟩, ⟨59, 60, by decide⟩⟩,
  ⟨.up, ⟨81, 176, by decide⟩, ⟨60, 61, by decide⟩⟩,
  ⟨.down, ⟨130, 176, by decide⟩, ⟨61, 62, by decide⟩⟩,
  ⟨.up, ⟨130, 171, by decide⟩, ⟨62, 63, by decide⟩⟩,
  ⟨.down, ⟨127, 171, by decide⟩, ⟨63, 64, by decide⟩⟩,
  ⟨.up, ⟨113, 167, by decide⟩, ⟨64, 65, by decide⟩⟩,
  ⟨.down, ⟨133, 160, by decide⟩, ⟨65, 66, by decide⟩⟩,
  ⟨.up, ⟨131, 158, by decide⟩, ⟨66, 67, by decide⟩⟩,
  ⟨.down, ⟨131, 165, by decide⟩, ⟨67, 68, by decide⟩⟩,
  ⟨.up, ⟨109, 155, by decide⟩, ⟨68, 69, by decide⟩⟩,
  ⟨.down, ⟨129, 192, by decide⟩, ⟨69, 70, by decide⟩⟩,
  ⟨.up, ⟨101, 191, by decide⟩, ⟨70, 71, by decide⟩⟩,
  ⟨.down, ⟨114, 168, by decide⟩, ⟨71, 72, by decide⟩⟩,
  ⟨.up, ⟨97, 142, by decide⟩, ⟨72, 73, by decide⟩⟩,
  ⟨.down, ⟨92, 142, by decide⟩, ⟨73, 74, by decide⟩⟩,
  ⟨.up, ⟨90, 155, by decide⟩, ⟨74, 75, by decide⟩⟩,
  ⟨.down, ⟨122, 170, by decide⟩, ⟨75, 76, by decide⟩⟩,
  ⟨.up, ⟨125, 184, by decide⟩, ⟨76, 77, by decide⟩⟩,
  ⟨.down, ⟨121, 159, by decide⟩, ⟨77, 78, by decide⟩⟩,
  ⟨.up, ⟨121, 154, by decide⟩, ⟨78, 79, by decide⟩⟩,
  ⟨.down, ⟨120, 154, by decide⟩, ⟨79, 80, by decide⟩⟩,
  ⟨.up, ⟨120, 174, by decide⟩, ⟨80, 81, by decide⟩⟩,
  ⟨.down, ⟨144, 181, by decide⟩, ⟨81, 82, by decide⟩⟩,
  ⟨.up, ⟨111, 179, by decide⟩, ⟨82, 83, by decide⟩⟩,
  ⟨.down, ⟨54, 146, by decide⟩, ⟨83, 84, by decide⟩⟩,
  ⟨.up, ⟨54, 106, by decide⟩, ⟨84, 85, by decide⟩⟩,
  ⟨.down, ⟨67, 117, by decide⟩, ⟨85, 86, by decide⟩⟩,
  ⟨.up, ⟨86, 119, by decide⟩, ⟨86, 87, by decide⟩⟩,
  ⟨.down, ⟨99, 128, by decide⟩, ⟨87, 88, by decide⟩⟩,
  ⟨.up, ⟨95, 134, by decide⟩, ⟨88, 89, by decide⟩⟩,
  ⟨.down, ⟨96, 169, by decide⟩, ⟨89, 90, by decide⟩⟩,
  ⟨.up, ⟨115, 162, by decide⟩, ⟨90, 91, by decide⟩⟩,
  ⟨.down, ⟨135, 173, by decide⟩, ⟨91, 92, by decide⟩⟩,
  ⟨.up, ⟨135, 166, by decide⟩, ⟨92, 93, by decide⟩⟩,
  ⟨.down, ⟨123, 166, by decide⟩, ⟨93, 94, by decide⟩⟩,
  ⟨.up, ⟨123, 183, by decide⟩, ⟨94, 95, by decide⟩⟩,
  ⟨.down, ⟨148, 183, by decide⟩, ⟨95, 96, by decide⟩⟩,
  ⟨.up, ⟨139, 180, by decide⟩, ⟨96, 97, by decide⟩⟩,
  ⟨.down, ⟨153, 185, by decide⟩, ⟨97, 98, by decide⟩⟩,
  ⟨.up, ⟨153, 182, by decide⟩, ⟨98, 99, by decide⟩⟩,
  ⟨.down, ⟨138, 186, by decide⟩, ⟨99, 100, by decide⟩⟩,
  ⟨.up, ⟨145, 189, by decide⟩, ⟨100, 101, by decide⟩⟩,
  ⟨.down, ⟨156, 189, by decide⟩, ⟨101, 102, by decide⟩⟩,
  ⟨.up, ⟨156, 221, by decide⟩, ⟨102, 103, by decide⟩⟩,
  ⟨.down, ⟨195, 221, by decide⟩, ⟨103, 104, by decide⟩⟩,
  ⟨.up, ⟨195, 202, by decide⟩, ⟨104, 105, by decide⟩⟩,
  ⟨.down, ⟨196, 219, by decide⟩, ⟨105, 106, by decide⟩⟩,
  ⟨.up, ⟨199, 218, by decide⟩, ⟨106, 107, by decide⟩⟩,
  ⟨.down, ⟨204, 218, by decide⟩, ⟨107, 108, by decide⟩⟩,
  ⟨.up, ⟨204, 217, by decide⟩, ⟨108, 109, by decide⟩⟩,
  ⟨.down, ⟨203, 220, by decide⟩, ⟨109, 110, by decide⟩⟩,
  ⟨.up, ⟨190, 227, by decide⟩, ⟨110, 111, by decide⟩⟩,
  ⟨.down, ⟨188, 213, by decide⟩, ⟨111, 112, by decide⟩⟩,
  ⟨.up, ⟨200, 211, by decide⟩, ⟨112, 113, by decide⟩⟩,
  ⟨.down, ⟨198, 212, by decide⟩, ⟨113, 114, by decide⟩⟩,
  ⟨.up, ⟨198, 208, by decide⟩, ⟨114, 115, by decide⟩⟩,
  ⟨.down, ⟨197, 214, by decide⟩, ⟨115, 116, by decide⟩⟩,
  ⟨.up, ⟨197, 209, by decide⟩, ⟨116, 117, by decide⟩⟩,
  ⟨.down, ⟨201, 215, by decide⟩, ⟨117, 118, by decide⟩⟩,
  ⟨.up, ⟨206, 216, by decide⟩, ⟨118, 119, by decide⟩⟩,
  ⟨.down, ⟨207, 222, by decide⟩, ⟨119, 120, by decide⟩⟩,
  ⟨.up, ⟨207, 229, by decide⟩, ⟨120, 121, by decide⟩⟩,
  ⟨.down, ⟨223, 229, by decide⟩, ⟨121, 122, by decide⟩⟩,
  ⟨.up, ⟨224, 230, by decide⟩, ⟨122, 123, by decide⟩⟩,
  ⟨.down, ⟨225, 231, by decide⟩, ⟨123, 124, by decide⟩⟩,
  ⟨.up, ⟨225, 232, by decide⟩, ⟨124, 125, by decide⟩⟩,
  ⟨.down, ⟨228, 232, by decide⟩, ⟨125, 126, by decide⟩⟩
]

def verifyAll : IO Unit := do
  let mut totalChecks := 0
  for sp in allSamples do
    let xs := polyNat sp.prices
    let gotL0Etp := etpFirstEnd xs 0
    let gotL0C9 := carryNineWinnerFast xs 0
    if gotL0Etp != sp.l0Etp then
      throw <| IO.userError s!"Sample {sp.sid} L0 ETP mismatch: got {repr gotL0Etp} expected {repr sp.l0Etp}"
    if gotL0C9 != sp.l0C9 then
      throw <| IO.userError s!"Sample {sp.sid} L0 C9 mismatch: got {repr gotL0C9} expected {repr sp.l0C9}"
    totalChecks := totalChecks + 2
    -- 短样本额外校验快速入口与主干 winners 完全一致
    if xs.length ≤ 16 then
      if winnerViaRule rCarryNineDef 0 xs [] 0 != gotL0C9 then
        throw <| IO.userError s!"Sample {sp.sid} C9 fast vs winners mismatch"
      for p in candParams do
        if winnerViaRule (candRule p.1 p.2.1 p.2.2) 0 xs [] 0 != candWinnerFast p xs 0 then
          throw <| IO.userError s!"Sample {sp.sid} cand fast vs winners mismatch"
      totalChecks := totalChecks + 8
    let (gotL1Etp, gotL1C9) := match l1StageCand0 xs with
      | none => (none, none)
      | some l1 => (etpFirstEnd l1 0, carryNineWinnerFast l1 0)
    if gotL1Etp != sp.l1Etp then
      throw <| IO.userError s!"Sample {sp.sid} L1 ETP mismatch: got {repr gotL1Etp} expected {repr sp.l1Etp}"
    if gotL1C9 != sp.l1C9 then
      throw <| IO.userError s!"Sample {sp.sid} L1 C9 mismatch: got {repr gotL1C9} expected {repr sp.l1C9}"
    totalChecks := totalChecks + 2
    for (p, exp) in candParams.zip sp.expected do
      let got := runTowerCuts p xs
      if got != exp then
        throw <| IO.userError s!"Sample {sp.sid} cand mismatch: got {repr got} expected {repr exp}"
      totalChecks := totalChecks + 1
  -- BTC 126 段行情实盘对拍（起点 0 与后缀起点 19）
  for p in candParams do
    let got := runTowerCuts p btcSegs
    if got != (0, false, []) then
      throw <| IO.userError s!"BTC cand mismatch: got {repr got}"
    totalChecks := totalChecks + 1
  let btc19 := btcSegs.drop 19
  let c0_19 := runTowerCuts (.afterK, .current, false) btc19
  let c1_19 := runTowerCuts (.fromStop, .current, false) btc19
  let c13_19 := runTowerCuts (.fromStop, .current, true) btc19
  if c0_19 != (2, true, [[0, 8, 12, 16, 20, 25], [0, 20]]) then
    throw <| IO.userError s!"BTC19 C0 mismatch: {repr c0_19}"
  if c1_19 != (2, true, [[0, 8, 12, 16, 20, 25, 30, 38, 42, 65, 71, 84, 88, 102], [0, 20, 71]]) then
    throw <| IO.userError s!"BTC19 C1 mismatch: {repr c1_19}"
  if c13_19 != c1_19 then
    throw <| IO.userError s!"BTC19 C13 mismatch: {repr c13_19}"
  totalChecks := totalChecks + 3
  if etpFirstEnd btcSegs 0 != none then
    throw <| IO.userError "BTC L0 ETP mismatch"
  if carryNineWinnerFast btcSegs 0 != some 4 then
    throw <| IO.userError "BTC L0 C9 mismatch"
  totalChecks := totalChecks + 2
  match l1StageC9 btcSegs with
  | none => throw <| IO.userError "BTC C9 L1 missing"
  | some c9L1 =>
    let e1 := etpFirstEnd c9L1 0
    let w0 := candWinnerFast (.afterK, .current, false) c9L1 0
    if e1.isNone || w0.isNone || e1 == w0 then
      throw <| IO.userError s!"BTC C9 L1 ETP vs C0 mismatch: e1={repr e1} w0={repr w0}"
    IO.println s!"BTC C9 L1 len={c9L1.length} etp={repr e1} C0_win={repr w0}"
    totalChecks := totalChecks + 1
  IO.println s!"CROSSCHECK_PASS samples={allSamples.length} totalChecks={totalChecks}"

#eval verifyAll

end ChanExplore.Step2477.CrossCheck
