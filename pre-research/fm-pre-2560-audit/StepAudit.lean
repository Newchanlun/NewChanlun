import R5_StepWitnesses

namespace AuditSteps
open Chan.Defs.Base
open Fm2560Witness (exSaw7 exSaw13 exClimb14 exClimb24)
abbrev F := LocalFractal Int
abbrev B := MergedBar Int
def edge (r : PenRule) (bs : List B) (x y : F) := decide (ValidPenPair r bs x y)
def anchor (r : PenRule) (bs : List B) : List F :=
  let stack := (scanLocalFractals bs).foldl (penPivots.stepPivots (edge r bs)) []
  match stack with
  | [] => []
  | c :: _ => (c.first.1 :: c.first.2).reverse

/-- 从初态至首次无修补，记录所有状态。指定次数内未读到终态则返回空选项。 -/
def walk (repair : List F → Option (List F)) : Nat → List (List F) → List F → Option (List (List F))
  | 0, _, _ => none
  | k+1, history, now =>
    match repair now with
    | none => some ((now :: history).reverse)
    | some next => walk repair k (now :: history) next

def trace (r : PenRule) (bs : List B) (t : PenTiePolicy) :=
  let V := scanLocalFractals bs
  walk (penPivots.penRepair t (edge r bs) V none) (2 * V.length^2 + 1) [] (anchor r bs)
def count (r : PenRule) (bs : List B) (t : PenTiePolicy) : Option Nat := do
  let path ← trace r bs t
  let last ← path.getLast?
  if last == penPivots r bs t then some (path.length - 1) else none
def witnessData : List (PenRule × List B) :=
  [(oldPenRule, exSaw7), (disjointFractalPenRule newPenRule, exSaw13), (oldPenRule, exClimb14), (sixBarPenRule, exClimb24)]
def readings := witnessData.map fun (r,bs) => ((scanLocalFractals bs).length, count r bs .preferLater)
theorem fourCounts : readings = [(5,some 2),(11,some 5),(11,some 6),(21,some 14)] := by decide
#eval readings
def rankChange (r : PenRule) (bs : List B) (i : Nat) := Id.run do
  let t := PenTiePolicy.preferLater
  let V := scanLocalFractals bs
  return (do
    let path ← trace r bs t
    let before ← path[i]?
    let after ← path[i+1]?
    let a ← before.head?
    let replacement ← after[1]?
    return (before.map LocalFractal.center, after.map LocalFractal.center,
      Fm2560.pivotRank t V a, Fm2560.pivotRank t V replacement))
#eval rankChange oldPenRule exClimb14 0
#eval rankChange sixBarPenRule exClimb24 8

/-- 等值破平暴露逆蕴含的反例。 -/
theorem saturatedNeedNotBeFixed :
    let V := scanLocalFractals exSaw7
    let init := anchor oldPenRule exSaw7
    penChoicesSaturated oldPenRule exSaw7 V none init = true ∧
    (penPivots.penRepair .preferLater (edge oldPenRule exSaw7) V none init).isSome = true := by decide

/-- 固定 LCG 种子 2560，每次乘 1664525 加 1013904223 取低 32 位，等分五档取整。 -/
def samples : List (List Int) := [[1,2,3,2,2,3,3,4,4,3,1,4,1,2,2,3,3,1,3,4],
  [3,1,0,4,2,1,1,1,3,2,3,0,2,3,1,4,2,2,0,3,2],
  [2,0,3,0,4,1,4,4,4,2,1,0,2,2,0,1,3,0,0,2,0,0],
  [0,2,1,3,4,1,1,0,2,1,2,1,0,4,3,0,2,4,3,2,2,4,0],
  [0,2,1,0,2,3,2,0,3,0,2,4,4,0,3,4,0,0,3,0,1,2,4,3],
  [3,0,0,3,1,4,4,1,2,0,1,3,0,1,2,3,0,3,2,2,3,4,0,4,3],
  [0,0,1,1,1,2,2,0,2,4,3,0,3,4,0,1,1,1,3,0,3,1,0,0,3,2],
  [4,3,2,4,0,1,1,1,1,3,0,4,2,0,3,0,1,0,3,2,3,1,0,1,2,4,1],
  [3,2,3,2,3,4,2,1,3,3,4,4,1,1,3,4,3,3,0,0,1,0,0,1,4,2,0,4],
  [3,3,2,4,2,1,4,4,3,0,3,2,0,0,1,4,3,0,0,3,4,3,3,2,4,2,0,1,2],
  [2,4,4,1,3,0,1,3,3,4,2,2,3,1,4,3,4,3,3,3,4,0,0,1,3,0,4,1,4,0,2],
  [1,0,2,0,0,0,3,1,0,3,3,2,3,3,4,2,4,2,4,0,1,4,2,1,4,1,4,4,2,3,2,2],
  [0,4,2,3,1,1,0,3,3,0,1,3,1,1,2,2,2,0,2,1,3,2,3,3,1,3,1,0,4,1,4,2,4],
  [3,4,4,2,4,4,3,2,0,0,4,2,3,0,1,0,3,4,2,0,4,1,1,4,4,3,2,2,3,4,1,1,1,2],
  [0,0,4,4,0,0,0,3,2,1,3,3,4,0,4,4,2,1,3,2,4,1,3,3,2,0,3,3,4,2,1,4,4,2,4],
  [2,2,3,4,0,3,4,0,4,3,1,4,3,2,0,4,3,4,3,1,0,4,0,0,4,4,0,3,0,0,4,4,1,3,1,3],
  [2,3,3,1,2,0,2,2,3,4,4,0,3,4,4,1,2,4,0,0,0,4,0,1,3,2,3,1,2,1,3,3,3,2,0,4,1],
  [4,0,4,3,0,3,0,4,2,4,4,1,2,4,3,4,3,2,3,0,1,4,0,0,2,0,1,2,4,3,3,1,1,4,0,0,3,3],
  [0,4,4,3,4,1,4,2,1,3,2,0,1,1,3,3,2,1,4,2,3,4,1,0,3,2,2,3,1,3,3,3,1,2,0,2,2,4,2],
  [0,2,3,4,0,4,4,3,0,1,1,4,2,1,3,2,1,1,2,3,0,2,2,4,3,4,1,4,0,3,1,1,3,3,1,0,1,1,0,2]]
def barsOf (ps : List Int) : List B :=
  ps.zipIdx.map fun (p,i) => MergedBar.singleton ⟨p,p+3,by omega⟩ i
def rules := [oldPenRule,newPenRule,sixBarPenRule,disjointFractalPenRule newPenRule]
def ties : List PenTiePolicy := [.preferEarlier,.preferLater]
def rows := samples.map fun ps =>
  let bs := barsOf ps
  (ps.length, (scanLocalFractals bs).length,
    rules.flatMap fun r => ties.map fun t => count r bs t)
#eval rows
#guard rows.length == 20 && rows.all (fun (_,n,cs) => cs.length == 8 && cs.all (fun c => c.any (· ≤ 2*n^2)))
end AuditSteps
