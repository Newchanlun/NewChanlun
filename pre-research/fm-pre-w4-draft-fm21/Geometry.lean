import Chan.Proofs.CanonicalTowerHistory

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower

def allTails : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => let rest := allTails xs; rest ++ rest.map (x :: ·)

def checkFlat (base : List (Seg Nat)) (up : Stage Nat) : Bool :=
  let intervals := up.raw.zip up.raw.tail
  up.items.length == intervals.length &&
    (up.items.zip intervals).all (fun (s,l,h) =>
      decide (BlockRule.coarsen base l h .firstSegment = some s))

def checkStages (base : List (Seg Nat)) (s : Stage Nat) : Nat → Option Nat
  | 0 => some 0
  | k+1 => do
    let mut count := 0
    for tail in (allTails s.raw.tail).filter (!·.isEmpty) do
      let (_,up) ← s.ascend .firstSegment (0::tail)
      if !checkFlat base up then none
      else
        let n ← checkStages base up k
        count := count+1+n
    return count

def lists (a : List Nat) : Nat → List (List Nat)
  | 0 => [[0]]
  | n+1 => (lists a n).flatMap (fun p => a.map (· :: p))

def isAlt (xs : List (Seg Nat)) : Bool :=
  (xs.zip xs.tail).all (fun (x,y) => x.dir != y.dir)

def decorated (xs : List (Seg Nat)) : List (Seg Nat) :=
  xs.zipIdx.map fun (s,i) =>
    {s with
      source := ⟨(7*i)%5,(7*i)%5+1,by omega⟩,
      entry := s.exit, exit := s.entry, entryInside := s.exitInside, exitInside := s.entryInside }

def main : IO Unit := do
  let mut count := 0
  let mut paths := 0
  let mut inputs := 0
  for n in List.range 8 do
    for p in lists [0,1,2] n do
      let xs := prices p
      if isAlt xs then
        inputs := inputs+1
        for base in [xs,decorated xs] do
          let stage : Stage Nat := ⟨base,List.range (base.length+1)⟩
          let some r := checkStages base stage 3
            | throw (IO.userError s!"粗化不传递：{p}")
          paths := paths+r
          count := count+1
  IO.println s!"价位输入 {inputs}；含独立端价和来源变体 {count}；三层内成功粗化 {paths}；不符 0"
