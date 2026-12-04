import ChanTest.Lesson81Input
import ChanTest.Lesson81Inspect
import ChanTest.ClosedFixtures

namespace FM33.Lesson81
open Chan.Defs.Base Chan.Defs.Alt

structure Delta where
  vertices : List Int
  baseline : List (Nat × Nat × String)
  variant : List (Nat × Nat × String)
  cause : String

structure Counts where
  total : Nat := 0
  invalid : Nat := 0
  changed : Nat := 0
  simultaneous : Nat := 0
  firstThree : Array Delta := #[]
  other : Array Delta := #[]

def afterCommon (a b : List (Segment Int)) : List (Segment Int) :=
  match a, b with
  | x :: xs, y :: ys => if x = y then afterCommon xs ys else b
  | _, _ => b

def classifyDelta (ps : List (Pen Int)) (old new : List (Segment Int)) : String := Id.run do
  let some s := (afterCommon old new).head? | return "变体没有首个新段"
  let rest := ps.drop s.firstPen
  let n := 3+s.more.length
  let pre := rest.take n
  let post := rest.drop n
  let d := s.a.dir
  unless s.endedBy == some .secondFractal && (segmentBreak .main d pre post).isNone &&
      segmentBreak81 .main d pre post == some .secondFractal do
    return "首个新段的确认方式或两次 segmentBreak 不符"
  let some p := probeSecond d pre post | return "没有第二种情况的观察种子"
  let some t := p.steps.getLast? | return "没有终止笔"
  unless t.crossed && t.formed && t.updated.turned && t.updated.counter && !t.input.counter &&
      t.oldAtStep.isNone && t.newAtStep == some .secondFractal do
    return s!"终止笔 {s.firstPen+t.i+1} 未同时创极值和首成第二分型"
  return s!"同时：候选顶点 {s.firstPen+n}，笔 {s.firstPen+t.i+1}，{t.price} 越过 {p.tip}"

def assess (st : Counts) (xs : List Int) : Counts := Id.run do
  let st := {st with total := st.total+1}
  let ps := FM33.Eval.fromDir .up xs
  unless FM33.Eval.loyal xs ps do
    return {st with invalid := st.invalid+1}
  let old := segmentTrace .main ps 0
  let new := segmentTrace81 .main ps 0
  if old == new then return st
  let why := classifyDelta ps old new
  let both := why.startsWith "同时："
  let sample : Delta := ⟨xs,rows old,rows new,why⟩
  return {st with
    changed := st.changed+1
    simultaneous := st.simultaneous+both.toNat
    firstThree := if st.firstThree.size < 3 then st.firstThree.push sample else st.firstThree
    other := if !both && st.other.size < 3 then st.other.push sample else st.other }

-- Strict alternating prices; each path is visited once, in lexicographic order.
def visit (remaining : Nat) (x : Nat) (up : Bool) (rev : List Int) (st : Counts) : Counts :=
  match remaining with
  | 0 => assess st rev.reverse
  | n+1 => Id.run do
    let mut st := st
    for y in [:6] do
      if (if up then x < y else y < x) then
        st := visit n y (!up) (Int.ofNat y :: rev) st
    return st

-- Independently count paths by propagating multiplicities to each terminal price.
def totalByDP (n : Nat) : Nat := Id.run do
  let mut counts := Array.replicate 6 1
  for i in [:n] do
    counts := (List.range 6).toArray.map fun y =>
      (List.range 6).foldl (fun sum x =>
        if (if i % 2 = 0 then x < y else y < x) then sum + counts[x]! else sum) 0
  return counts.foldl (·+·) 0

def showDelta (tag : String) (d : Delta) : IO Unit :=
  IO.println s!"{tag} {d.vertices} old={repr d.baseline} new={repr d.variant} {d.cause}"

def runEnum : IO Unit := do
  let mut total := 0
  let mut changed := 0
  let mut simultaneous := 0
  let mut remainingExamples := 3
  for n in [3:10] do
    let mut s : Counts := {}
    for x in [:6] do
      s := visit n x true [Int.ofNat x] s
    let independent := totalByDP n
    IO.println s!"n={n} total={s.total} dp={independent} invalid={s.invalid} changed={s.changed} simultaneous={s.simultaneous}"
    unless independent == s.total && s.invalid == 0 do
      throw (IO.userError s!"枚举或笔构造核对失败：n={n}")
    for d in s.firstThree do
      if remainingExamples > 0 then
        showDelta "shortest" d
        remainingExamples := remainingExamples-1
    for d in s.other do
      showDelta "other" d
    total := total+s.total
    changed := changed+s.changed
    simultaneous := simultaneous+s.simultaneous
  IO.println s!"TOTAL total={total} changed={changed} simultaneous={simultaneous} other={changed-simultaneous}"

end FM33.Lesson81

def main : IO Unit := FM33.Lesson81.runEnum
