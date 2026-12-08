import Chan.Proofs.LevelTowerBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics

namespace SearchGap

def rC : BlockRule.{0} := carryNineRule CarryNineParams.default
def rN : BlockRule.{0} := noCapRule
def rS : BlockRule.{0} := sameLevelRule 0 noCapRule

def walkLayer (r : BlockRule.{0}) (k : Nat) (xs : List (Seg Nat)) : List Nat :=
  let rec go (fuel : Nat) (past : List Nat) (i : Nat) : List Nat :=
    match fuel with
    | 0 => [i]
    | fuel + 1 =>
      let ends := r.ends k xs past i
      let wins := (ends.filter fun q => r.preferred k xs past i q.1).map Prod.fst
      match wins with
      | [j] => i :: go fuel (i :: past) j
      | _ => [i]
  match go (xs.length + 1) [] 0 with
  | [_] => []
  | cuts => cuts

def canonicalCuts (r : BlockRule.{0}) (xs : List (Seg Nat)) : List (List Nat) :=
  let rec go (fuel : Nat) (k : Nat) (st : Stage Nat) : List (List Nat) :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      let lc := walkLayer r k st.items
      if lc.length < 2 then []
      else
        let raw := lc.filterMap fun idx => st.raw[idx]?
        match st.ascend .firstSegment raw with
        | none => []
        | some (_, up) => raw :: go fuel (k + 1) up
  go (xs.length + 2) 0 ⟨xs, List.range (xs.length + 1)⟩

def firstEnd (r : BlockRule.{0}) (xs : List (Seg Nat)) : Option Nat :=
  let ends := r.ends 0 xs [] 0
  let wins := (ends.filter fun q => r.preferred 0 xs [] 0 q.1).map Prod.fst
  match wins with
  | [j] => some j
  | _ => none

def mkSegPair (d : Dir) (lo hi idx : Nat) : Seg Nat :=
  let a := min lo hi
  let b := max lo hi
  have h : a ≤ b := min_le_max
  Seg.ofBounds d ⟨a, b, h⟩ ⟨idx, idx + 1, by omega⟩
    (if d == .up then a else b) (if d == .up then b else a)
    (by by_cases hd : (d == .up) = true <;> simp [hd, h])
    (by by_cases hd : (d == .up) = true <;> simp [hd, h])

def allBars (maxVal : Nat) : List (Nat × Nat) :=
  (List.range (maxVal + 1)).flatMap fun a =>
    (List.range (maxVal + 1 - a)).map fun d => (a, a + d)

def genBarSeqs (bars : List (Nat × Nat)) : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | n + 1 =>
    let rest := genBarSeqs bars n
    bars.flatMap fun b => rest.map (b :: ·)

def toSegs (bs : List (Nat × Nat)) : List (Seg Nat) :=
  bs.zipIdx.map fun ((a, b), i) =>
    mkSegPair (if i % 2 == 0 then Dir.up else Dir.down) a b i

def searchGeneral (len maxVal : Nat) : IO Unit := do
  let bars := allBars maxVal
  let seqs := genBarSeqs bars len
  let mut anySep : Option (List (Nat × Nat) × List (List Nat) × List (List Nat) × List (List Nat)) := none
  let mut allNonemptyCuts : Option (List (Nat × Nat) × List (List Nat) × List (List Nat) × List (List Nat)) := none
  let mut allNonemptyEnds : Option (List (Nat × Nat) × Option Nat × Option Nat × Option Nat) := none
  for bs in seqs do
    let xs := toSegs bs
    let cC := canonicalCuts rC xs
    let cN := canonicalCuts rN xs
    let cS := canonicalCuts rS xs
    if anySep.isNone && cC != cN && cC != cS && cN != cS then
      anySep := some (bs, cC, cN, cS)
    if allNonemptyCuts.isNone && !cC.isEmpty && !cN.isEmpty && !cS.isEmpty &&
        cC != cN && cC != cS && cN != cS then
      allNonemptyCuts := some (bs, cC, cN, cS)
    if allNonemptyEnds.isNone then
      let eC := firstEnd rC xs
      let eN := firstEnd rN xs
      let eS := firstEnd rS xs
      if eC.isSome && eN.isSome && eS.isSome && eC != eN && eC != eS && eN != eS then
        allNonemptyEnds := some (bs, eC, eN, eS)
    if anySep.isSome && allNonemptyCuts.isSome && allNonemptyEnds.isSome then
      break
  IO.println s!"[General AltSeq] len={len} (maxVal={maxVal}, seqs={seqs.length}):"
  IO.println s!"  anySep         = {anySep}"
  IO.println s!"  allNonemptyCut = {allNonemptyCuts}"
  IO.println s!"  allNonemptyEnd = {allNonemptyEnds}"

#eval searchGeneral 4 2
#eval searchGeneral 5 2

-- 也检查一下一般 AltSeq 长度 5，核固定为前 3 段 (0,1),(0,1),(0,1) 时，更大 maxVal 是否有 allNonemptyCut / allNonemptyEnd
def searchFixedSeed (tailLen maxVal : Nat) : IO Unit := do
  let bars := allBars maxVal
  let tails := genBarSeqs bars tailLen
  let seed : List (Nat × Nat) := [(1, 2), (1, 2), (1, 2)]
  let mut anySep : Option (List (Nat × Nat) × List (List Nat) × List (List Nat) × List (List Nat)) := none
  let mut allNonemptyCuts : Option (List (Nat × Nat) × List (List Nat) × List (List Nat) × List (List Nat)) := none
  let mut allNonemptyEnds : Option (List (Nat × Nat) × Option Nat × Option Nat × Option Nat) := none
  for t in tails do
    let bs := seed ++ t
    let xs := toSegs bs
    let cC := canonicalCuts rC xs
    let cN := canonicalCuts rN xs
    let cS := canonicalCuts rS xs
    if anySep.isNone && cC != cN && cC != cS && cN != cS then
      anySep := some (bs, cC, cN, cS)
    if allNonemptyCuts.isNone && !cC.isEmpty && !cN.isEmpty && !cS.isEmpty &&
        cC != cN && cC != cS && cN != cS then
      allNonemptyCuts := some (bs, cC, cN, cS)
    if allNonemptyEnds.isNone then
      let eC := firstEnd rC xs
      let eN := firstEnd rN xs
      let eS := firstEnd rS xs
      if eC.isSome && eN.isSome && eS.isSome && eC != eN && eC != eS && eN != eS then
        allNonemptyEnds := some (bs, eC, eN, eS)
    if anySep.isSome && allNonemptyCuts.isSome && allNonemptyEnds.isSome then
      break
  IO.println s!"[FixedSeed len={3 + tailLen}] (maxVal={maxVal}, tails={tails.length}):"
  IO.println s!"  anySep         = {anySep}"
  IO.println s!"  allNonemptyCut = {allNonemptyCuts}"
  IO.println s!"  allNonemptyEnd = {allNonemptyEnds}"

#eval searchFixedSeed 2 3
#eval searchFixedSeed 3 3

-- 再测一个：在长度 6、前导段不成核（[0,3)不成核，[1,4)成核）时能不能三者不同？
-- 注意若 [0,3) 不成核，sameLevelRule 0 是 []，所以 allNonemptyCut 不可能，只可能 anySep（但 anySep 在 len=5 已经有了！）。
-- 再测一个：严格共端 Zigzag 在 len=5 时，扩大 maxVal=6 是否确实无 anySep！
def genAltStep (maxVal : Nat) (needUp : Bool) (acc : List Nat) : Nat → List (List Nat)
  | 0 => [acc.reverse]
  | rem + 1 =>
    match acc with
    | [] => []
    | last :: _ =>
      let nexts := (List.range (maxVal + 1)).filter fun v =>
        if needUp then last < v else v < last
      nexts.flatMap fun v => genAltStep maxVal (!needUp) (v :: acc) rem

def checkZigzagLen5 (maxVal : Nat) : IO Unit := do
  let paths := (List.range (maxVal + 1)).flatMap fun v => genAltStep maxVal true [v] 5
  let mut found : Option (List Nat × List (List Nat) × List (List Nat) × List (List Nat)) := none
  for pts in paths do
    let xs := prices pts
    let cC := canonicalCuts rC xs
    let cN := canonicalCuts rN xs
    let cS := canonicalCuts rS xs
    if cC != cN && cC != cS && cN != cS then
      found := some (pts, cC, cN, cS)
      break
  IO.println s!"[Zigzag len=5, maxVal={maxVal}, paths={paths.length}] anySep = {found}"

#eval checkZigzagLen5 5

end SearchGap
