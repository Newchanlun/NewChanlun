import ChanExplore.SegMin
import ChanExplore.ComboGate
import ChanTest.ClosedFixtures

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474 (SegRow projSegs projRows runC1)
open FM33.Absorb (Row Win sizes openRow confirmedRows)
open FM33.Absorb.B (rowAt shift)
open FM33.Combo.Variants (traceD3 reduceB1)
open FM33.ComboGate (runGateNext)
open FM33.Step4 (RawSegValid)
open FM33.Step5
open FM33.SegMin (traceSegMin runSegMin)

local instance : Inhabited Dir := ⟨.up⟩
local instance : Inhabited SegTermKind := ⟨.noGap⟩

def isPrefix {α} [BEq α] (xs ys : List α) : Bool :=
  xs == ys.take xs.length

def confSegRows (rs : List SegRow) : List SegRow :=
  rs.filter fun r => r.2.2.isSome

def badRaw (ps : List (Pen Int)) (rs : List SegRow) (closed : Bool) : Nat :=
  rs.countP fun r => r.2.2.isSome == closed && !decide (RawSegValid ps r)

def fmtK : Option SegTermKind → String
  | none => "O" | some .noGap => "N" | some .secondFractal => "F"

def fmtRows (rs : List SegRow) : String :=
  "[" ++ String.intercalate "," (rs.map fun (a, b, k) => s!"({a}->{b},{fmtK k})") ++ "]"

def fmtDir : Dir → String | .up => "UP" | .down => "DOWN"

structure Witness where
  len : Nat
  dir : Dir
  vs : List Int
  info : String
  deriving Inhabited

def keepShortest (cur : Option Witness) (cand : Witness) : Option Witness :=
  match cur with
  | none => some cand
  | some old => if cand.len < old.len then some cand else some old

def mergeW (a b : Option Witness) : Option Witness :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => if x.len ≤ y.len then some x else some y

def winnerTieLByPos (ps : List (Pen Int)) : Option (Nat × SegTermKind) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakTieL a.dir chunk after
    let _ ← segmentOfPens 0 (some r) chunk
    return (n, r)

def diffBreakKinds (cur : List (Pen Int)) : Bool × Bool := Id.run do
  let some a := cur.head? | return (false, false)
  let mut cFirst := false
  let mut cSecond := false
  for n in sizes cur.length do
    let chunk := cur.take n
    let after := cur.drop n
    let rS := breakTieL a.dir chunk after
    let rM := segmentBreak .main a.dir chunk after
    if rS != rM then
      match (stdFeatureSeq a.dir (featureSeq a.dir chunk)).getLast?, after with
      | some l, f :: _ =>
        let m := FM33.elem f chunk.length
        if hasFeatureGap l m then cSecond := true else cFirst := true
      | _, _ => pure ()
  return (cFirst, cSecond)

def shiftSegRows (off : Nat) (rs : List SegRow) : List SegRow :=
  rs.map fun (a, b, k) => (a + off, b + off, k)

partial def classifyDiff (ps : List (Pen Int)) : Bool × Bool × Bool × Bool := Id.run do
  let mut cur := ps
  for _ in [:ps.length + 1] do
    let wS := winnerTieL 0 0 cur
    let wM := match nextSegment .main 0 cur with
      | some s => if s.endedBy.isSome then some (3 + s.more.length, s.endedBy.get!) else none
      | none => none
    let sKey := wS.map fun w => (w.size, w.row.seg.endedBy.get!)
    if sKey != wM then
      let pT := winnerTieLByPos cur
      let cByTime := sKey != pT
      let (cFirst, cSecond) := diffBreakKinds cur
      let mut cF := cFirst
      let mut cS := cSecond
      if cByTime && !cF && !cS then
        for t in [6:cur.length + 1] do
          let (f1, s1) := diffBreakKinds (cur.take t)
          if f1 then cF := true
          if s1 then cS := true
      return (cF, false, cS, cByTime)
    else
      match wS with
      | none => return (false, false, false, false)
      | some w =>
        let k := w.row.confirmIdx.getD 0
        let rawTail := cur.drop (w.size + 1)
        let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k rawTail
        let nextRaw := cur.drop w.size
        if w.cut.extra == 0 && h == 0 then
          cur := nextRaw
        else
          let pos' := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) h
          let outActual := projRows (walkTieL reduceB1 pos' qs qs.length)
          let outNoAbsorb := shiftSegRows w.size (runSegMin nextRaw 0)
          if outActual == outNoAbsorb then
            cur := nextRaw
          else
            let cF :=
              if w.cut.extra == 0 then false
              else if h == 0 then true
              else
                let posOnlyFirst := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) 0
                let qsOnlyFirst := w.cut.apply rawTail
                let outOnlyFirst := projRows (walkTieL reduceB1 posOnlyFirst qsOnlyFirst qsOnlyFirst.length)
                outOnlyFirst != outNoAbsorb
            let cC :=
              if h == 0 then false
              else if w.cut.extra == 0 then true
              else
                let posOnlyFirst := shift (0 + ·) w.size w.cut.extra (k - w.cut.extra) 0
                let qsOnlyFirst := w.cut.apply rawTail
                let outOnlyFirst := projRows (walkTieL reduceB1 posOnlyFirst qsOnlyFirst qsOnlyFirst.length)
                outActual != outOnlyFirst
            let cF' := if !cF && !cC then w.cut.extra > 0 else cF
            let cC' := if !cF && !cC then h > 0 else cC
            return (cF', cC', false, false)
  return (false, false, false, false)
partial def checkDfs (d : Dir) (up : Bool) (x : Nat) (rev : List Int) (depth : Nat) : Nat → Array Nat
  | fuel => Id.run do
    let mut counts := #[0,0,0,0,0,0]
    if depth ≥ 1 then counts := counts.set! 0 1
    if depth ≥ 3 then
      let ps := FM33.Eval.fromDir d rev.reverse
      if runSegMin ps 0 != runC1 ps 0 then
        let (a,b,c,e) := classifyDiff ps
        let pos := match a,b,c,e with
          | true,false,false,false => 1
          | false,true,false,false => 2
          | false,false,true,false => 3
          | false,false,false,true => 4
          | _,_,_,_ => 5
        counts := counts.set! pos 1
    match fuel with
    | 0 => return counts
    | k+1 =>
      for y in [:6] do
        if (if up then x < y else y < x) then
          counts := counts.zipWith (·+·) (checkDfs d (!up) y (Int.ofNat y :: rev) (depth+1) k)
      return counts

def main : IO Unit := do
  for k in [7,8] do
    let mut tot := #[0,0,0,0,0,0]
    for x in [:6] do
      for d in [Dir.up, .down] do
        tot := tot.zipWith (·+·) (checkDfs d (d == Dir.up) x [Int.ofNat x] 0 k)
    IO.println s!"上限 {k}：{tot}"
