import Chan.Proofs.CanonicalTowerHistory
import Chan.Proofs.CutChainBasics
import Chan.Proofs.DirectionReadersStructure

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics

namespace FM21Independent

def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => let p := subsets xs; p ++ p.map (x :: ·)

def walks (p : Nat) (up : Bool) : Nat → List (List Nat)
  | 0 => [[p]]
  | n+1 => (List.range 3).flatMap fun q =>
    if (if up then p < q else q < p) then (walks q (!up) n).map (p :: ·) else []

def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun a => (words alphabet n).map (a :: ·)

def arbitrarySeg (up : Bool) (which : Nat) : Seg Nat :=
  let d : Dir := if up then .up else .down
  match which with
  | 0 => Seg.ofBounds d ⟨0,2,by decide⟩ ⟨8,9,by decide⟩ 2 0 (by decide) (by decide)
  | 1 => Seg.ofBounds d ⟨0,3,by decide⟩ ⟨0,4,by decide⟩ 1 3 (by decide) (by decide)
  | _ => Seg.ofBounds d ⟨4,4,by decide⟩ ⟨2,2,by decide⟩ 4 4 (by decide) (by decide)

def inputs (n : Nat) (fields : Bool) : List (List (Seg Nat)) :=
  if n = 0 then [[]] else
    [true,false].flatMap fun up =>
      if fields then (words [0,1,2] n).map fun ws =>
        ws.zipIdx.map fun (v,i) => arbitrarySeg (if i%2 = 0 then up else !up) v
      else (List.range 3).flatMap fun start => (walks start up n).map prices

def ownRule : BlockRule.{0} where
  rank k xs past i j :=
    if i < j && j ≤ xs.length && (j-i == 1 || (k + past.length + i + j) % 3 == 0)
    then some (k + 2*i + j) else none
  confirmed _ _ _ _ _ := false

def rules : List (String × BlockRule.{0}) :=
  [("CarryNine", carryNineRule CarryNineParams.default), ("SameLevel0", sameLevelRule 0 noCapRule),
    ("SameLevel1", sameLevelRule 1 (carryNineRule CarryNineParams.default)), ("NoCap", noCapRule), ("Hand", ownRule)]

def mkChain (n : Nat) (xs : List Nat) : Option (CutChain n) :=
  if h0 : xs ≠ [] then
    if h1 : xs.IsChain (· < ·) then
      if h2 : ∀ x ∈ xs, x ≤ n then some ⟨xs,h0,h1,h2⟩ else none
    else none
  else none

def mkNested (rs : List (CutChain n)) : Option (NestedCuts n) :=
  if h : ∀ p ∈ rs.zip rs.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks then some ⟨rs,h⟩ else none

def atDepth (chains : List (CutChain n)) : Nat → List (List (CutChain n))
  | 0 => [[]]
  | d+1 => chains.flatMap fun c =>
      (atDepth (chains.filter fun a => a.marks.all (c.marks.contains ·)) d).map (c :: ·)

def candidates (n height : Nat) (anchored : Bool) : List (NestedCuts n) :=
  let cs := (subsets (List.range (n+1))).filterMap (mkChain n)
  let cs := if anchored then cs.filter (fun c => c.marks.head? == some 0 && c.marks.length ≥ 2) else cs
  (List.range (height+1)).flatMap fun d => (atDepth cs d).filterMap mkNested

def asBase (xs : List (Seg Nat)) : Option (AltSeq Nat) :=
  if h : xs.IsChain (fun a b => a.dir ≠ b.dir) then some ⟨xs,h⟩ else none

def asTower (r : BlockRule.{0}) (base : AltSeq Nat)
    (part : NestedCuts base.items.length) : Option (LevelTower r .firstSegment base) :=
  let marks := part.rows.map CutChain.marks
  if ha : ∀ row ∈ part.rows, row.marks.head? = some 0 then
    if hr : (realize .firstSegment (Stage.bottom base) marks).isSome = true
    then some ⟨part,ha,hr⟩ else none
  else none

abbrev Counts := Array Nat
def bump (a : Counts) (i : Nat) (b := true) : Counts :=
  if b then a.modify i (·+1) else a

def testTower {r : BlockRule.{0}} {b : AltSeq Nat} (t : LevelTower r .firstSegment b) (a : Counts) : Counts := Id.run do
  let some (lv, top) := t.stages? | panic! "tower unrealized"
  let valid := ValidDecomp t
  let stages := lv.map Prod.fst ++ [top]
  let a := bump (bump (bump (bump a 0) 1 t.cuts.isEmpty) 2 (t.cuts.length == 1)) 3 valid
  let mut a := a
  for k in List.range (stages.length+1) do
    for i in List.range (b.items.length+1) do
      a := bump a 4
      let some upper := stages[k+1]? | continue
      if i+1 < upper.items.length then
        let lhs := t.closingDir? (k+1) i
        let rhs := (upper.items[i+1]?).map (fun s => s.dir.flip)
        a := bump (bump (bump (bump (bump (bump a 5) 6 (k+1 == lv.length))
          7 (k+1 < lv.length)) 8 (i+2 == upper.items.length)) 9 valid) 10 (lhs != rhs)
  return a

def parentGrid : IO Unit := do
  let mut a := Array.replicate 11 0
  for n in List.range 7 do
    for p in candidates n 3 false do
      a := bump (bump a 0) 1 p.rows.isEmpty
      for (hi,k) in p.rows.zipIdx do
        for (lo,i) in p.rows.zipIdx do
          if i < k then
            for (b,j) in (blocksOf hi).zipIdx do
              let yes := (blocksOf lo).filter fun c => b.1 ≤ c.1 && c.2 == b.2
              a := bump (bump (bump (bump (bump (bump (bump (bump (bump a 2)
                3 (i+1 == k)) 4 (i+1 < k)) 5 (j == 0)) 6 (j+1 == (blocksOf hi).length))
                7 (yes.length != 1)) 8 (yes == [b])) 9 (hi.marks.head? != some 0))
                10 (k+1 == p.rows.length)
  IO.println s!"parent={a}"

def main : IO Unit := do
  for fields in [false,true] do
    for (name,r) in rules do
      let mut a := Array.replicate 11 0
      let mut e := Array.replicate 9 0
      for n in List.range 5 do
        for xs in inputs n fields do
          let some b := asBase xs | panic! "bad input direction"
          let validTowers := (candidates b.items.length 3 true).filterMap (asTower r b)
          let canon := IsLocalCanonical (emptyTower r .firstSegment b)
          let anyNonEmptyValid := validTowers.any (fun t => !t.cuts.isEmpty && ValidDecomp t)
          let later := ((List.range xs.length).drop 1).any (fun i => !(r.ends 0 xs [] i).isEmpty)
          e := bump (bump (bump (bump (bump (bump (bump (bump (bump e 0)
            1 canon) 2 anyNonEmptyValid) 3 (canon && anyNonEmptyValid))
            4 (!canon && !anyNonEmptyValid)) 5 (canon && later))
            6 (n == 0)) 7 (n == 1)) 8 (!(r.ends 0 xs [] 0).isEmpty != anyNonEmptyValid)
          for t in validTowers do
            a := testTower t a
      IO.println s!"fields={fields} rule={name} seam={a} empty={e}"
      (← IO.getStdout).flush
  parentGrid

end FM21Independent

def main := FM21Independent.main
