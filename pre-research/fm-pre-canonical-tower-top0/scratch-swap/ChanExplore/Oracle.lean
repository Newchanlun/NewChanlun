import Chan.Defs.Level.NoCap
import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.Canonical

namespace Oracle
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order
abbrev X := List (Seg Nat)
def scan (xs : X) (seed fix : Nat) : Option (Nat × Nat) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    let start := z.stop - 1
    ((List.range (xs.length-start)).map (start+·)).findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let d := back.dir.flip
      let (cross,gap) := match d with
        | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
        | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
      let j := if gap then k else k+1
      if z.thirdAt d xs k then some (j,0) else
        if !(decide (k ≤ z.stop ∧ z.start + 3 ≤ k) && cross && hasExpansionAfter xs z k) then none else
        let m ← firstSeedFrom xs (k+1)
        let a := decide (k=z.stop ∧ k+3≤m) && (Center.window? xs k (k+3)).isSome
        let b := (z.departureIndex? .up xs <|> z.departureIndex? .down xs) != some k
        let c := !((List.range (extRun xs m - 2)).any fun e =>
          (Center.window? xs m (m+3+e)).any fun w =>
            match d, relPos z.zZone w.zZone with
            | .up,.expansionUp | .down,.expansionDown => true
            | _,_ => false)
        if (fix==1 && a)||(fix==2 && b)||(fix==3 && c) then none else
          some (j,a.toNat+2*b.toNat+4*c.toNat)
def runner (xs : X) (i f : Nat) (online : Bool) := do
  let s ← firstSeedFrom xs i
  if online then (List.range (xs.length+1)).findSome? (fun t => scan (xs.take t) s f)
  else scan xs s f
def code (p : Option Nat) := (p.map (·+1)).getD 0
def checkTower (r : BlockRule) (k : Nat) (s : Stage Nat) (fuel : Nat) : List Nat := Id.run do
  let mut cuts := [0]
  for _ in List.range (s.items.length+1) do
    let past := cuts.reverse.tail
    let i := cuts.getLast!
    let es := r.ends k s.items past i
    if es.isEmpty then break
    match (es.filter (fun e => r.preferred k s.items past i e.1)).map Prod.fst with
    | [j] => cuts := cuts ++ [j]
    | _ => return [1,0]
  if cuts.length == 1 then
    let bad := (List.range s.items.length).any fun i => !(r.ends k s.items [] i).isEmpty
    return [if bad then 2 else 0,0]
  let raw := cuts.map (s.raw[·]!)
  let some (lc,up) := s.ascend .firstSegment raw | return [99]
  if !(DeterministicBlocks r k s.items lc) then return [98]
  match fuel with
  | 0 => return [97]
  | f+1 =>
    let rest := checkTower r (k+1) up f
    return rest.head! :: (raw.map (·+1)) ++ [0] ++ rest.tail
def vals (xs : X) : List Nat := Id.run do
  let carry := carryNineRule CarryNineParams.default
  let sl := sameLevelRule 0 carry
  let mut out := []
  for i in List.range (xs.length+1) do
    let e := carry.ends 0 xs [] i
    out := out ++ (List.range (xs.length+1)).map fun j => code ((e.find? (·.1 == j)).map Prod.snd)
    let orig := ((noCapRule.ends 0 xs [] i).head?).map Prod.fst
    if orig != (runner xs i 0 true).map Prod.fst then return [91]
    out := out ++ [code orig, code (((sl.ends 0 xs [] i).head?).map Prod.fst),
      code ((firstSeedFrom xs i).map (·+3))]
    out := out ++ [1,2,3].map fun f => code ((runner xs i f true).map Prod.fst)
    if i<xs.length then out := out ++ [false,true].map (fun b => ((runner xs i 0 b).map Prod.snd).getD 0)
  let s : Stage Nat := ⟨xs,List.range (xs.length+1)⟩
  for r in [carry,noCapRule,sl,sameLevelRule 0 noCapRule,sameLevelRule 1 carry,sameLevelRule 1 noCapRule] do
    out := out ++ checkTower r 0 s (xs.length+1)
  return out
def decSeg (p i : Nat) : Seg Nat :=
  let l := p%100/10
  let h := p%10
  ⟨if p≥100 then .up else .down, ⟨min l h,max l h,(min_le_left _ _).trans (le_max_left _ _)⟩, ⟨i,i+1,by omega⟩⟩
end Oracle

def main (args : List String) : IO Unit := do
  let inp ← IO.FS.readFile args[0]!
  let expected ← IO.FS.readFile args[1]!
  let rows := (inp.trimAscii.toString.splitOn "\n")
  let want := (expected.trimAscii.toString.splitOn "\n")
  unless rows.length == want.length do throw <| IO.userError "row count differs"
  for (s,e) in rows.zip want do
    let xs := ((s.splitOn " ").map String.toNat!).zipIdx.map (fun (v,i) => Oracle.decSeg v i)
    let got := String.intercalate " " ((Oracle.vals xs).map toString)
    unless got == e.trimAscii.toString do throw <| IO.userError s!"input={s}\nexpected={e}\nLean={got}"
  IO.println s!"Lean checked {rows.length} distinct inputs; all fields identical."
