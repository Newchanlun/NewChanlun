import ChanTest.Lesson81Input
import ChanTest.Lesson81Inspect

namespace FM33.Lesson81
open Chan.Defs.Base Chan.Defs.Alt
open FM33.Absorb.Eval (rawBars pensOf penData expectedPens)

def fixture7852 : List ℚ := [0,2,1,7,5,6,3,7,5,8]

def breakData : Option SegTermKind → String
  | none => "none"
  | some .noGap => "some .noGap"
  | some .secondFractal => "some .secondFractal"

def showProbe (label : String) (vs : List ℚ) : IO Unit := do
  let ps := pensOf vs
  unless ps.length == 9 && decide (penData ps = expectedPens .up vs) do
    throw (IO.userError s!"{label}: 笔解析不一致 {repr (penData ps)}")
  let pre := ps.take 3
  let post := ps.drop 3
  let exactOld := segmentBreak .main .up pre post
  let exactNew := segmentBreak81 .main .up pre post
  IO.println s!"{label} segmentBreak={breakData exactOld}; segmentBreak81={breakData exactNew}"
  let some p := probeSecond .up pre post | throw (IO.userError s!"{label}: 无第二种情况种子")
  IO.println s!"  l={repr (data p.left)} f={repr (data p.first)} tip={p.tip} base={p.base}"
  for step in p.steps do
    IO.println s!"  pen={step.i+1} price={step.price} advances={step.crossed} currentFractal={step.formed}"
    IO.println s!"    incoming={repr (stateData step.input)} updated={repr (stateData step.updated)} atPen={breakData step.oldAtStep}/{breakData step.newAtStep}"
  IO.println s!"  old={repr (rows (segmentTrace .main ps 0))} variant={repr (rows (segmentTrace81 .main ps 0))}"

def runVariant : IO Unit := do
  for (label,vs,count) in cases81 do
    let ps := pensOf vs
    unless ps.length == 9 && decide (penData ps = expectedPens .up vs) do
      throw (IO.userError s!"{label}: 笔解析不一致 {repr (penData ps)}")
    let ss := segmentTrace81 .main ps 0
    IO.println s!"{label} variant: {ss.length} {repr (rows ss)} match={intended ss count}"
  for (label,vs) in FM33.Absorb.Eval.inputs do
    let ps := pensOf vs
    let exact := ps.length == 11 && decide (penData ps = expectedPens .down vs)
    let a := segmentTrace .main ps 0
    let b := segmentTrace81 .main ps 0
    IO.println s!"79 {label}: raw={(rawBars vs).length} pens={ps.length} exact={exact} old={repr (rows a)} variant={repr (rows b)} eq={decide (a = b)}"

#eval showProbe "1g" case1g
#eval showProbe "2g" case2g
#eval runVariant
#eval do
  let ps := pensOf fixture7852
  IO.println s!"078:52 nominal chunks 0→3 / 3→6 / 6→9 admissible: {([0,3,6].map fun i => (segmentOfPens i none ((ps.drop i).take 3)).isSome)}"
  showProbe "078:52" fixture7852

end FM33.Lesson81
