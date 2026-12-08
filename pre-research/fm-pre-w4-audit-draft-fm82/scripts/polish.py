"""整理已检查的起草模块及分离两条二买读法。"""
from pathlib import Path
root = Path("draft/formal_math/Chan/Audit")
sep = root / "Separation/Fm82ThirdPoints.lean"
source = sep.read_text()
start = source.index("/-- B-11：同一五段反例否证")
end = source.index("def missedEntrySteps", start)
refute = source[start:end].rstrip()
sep.write_text(source[:start] + source[end:])
(root / "Math/Fm82ThirdPointRefutation.lean").write_text(f"""module

public import Chan.Audit.Separation.Fm82ThirdPoints

/-!
# FM-82：B-11 固定首对读法仅加交替前提仍不等价
-/

@[expose] public section

namespace Chan.Audit.Math.Fm82ThirdPointRefutation

open Chan.Audit.Separation.CenterChoice Chan.Audit.Separation.Fm82ThirdPoints

{refute}

end Chan.Audit.Math.Fm82ThirdPointRefutation
""")
second = root / "Separation/Fm82SecondBuy.lean"
source = second.read_text()
start = source.index("/-- 主干二买已判真")
end = source.index("/-- B-10 附录第 5 条", start)
source = source[:start] + """/-- 先独立确认一买与反弹、回试的完成段，再读取三个实际末价；不调用版本四信号。 -/
def completedPairPrices? (d : Decomposition ℚ) (j : StrengthJudge ℚ) (cut : Nat) :
    Option (ℚ × ℚ × ℚ) := do
  if cut < 3 || !isFirstBuy d j (cut - 2) then none else
    let reboundSeg ← d.steps[cut - 2]?
    let retestSeg ← d.steps[cut - 1]?
    if reboundSeg.dir != .up || retestSeg.dir != .down then none else
      let (_, low) ← d.prices? (cut - 3)
      let (_, rebound) ← d.prices? (cut - 2)
      let (_, retest) ← d.prices? (cut - 1)
      some (low, rebound, retest)

/-- 已完成段对上的版本四纯位置价格条件。 -/
def positionOfPrices (low rebound retest : ℚ) : Bool :=
  decide (low < rebound ∧ retest < rebound)

/-- 已完成段对上的版本一：纯位置条件与不破一买价。 -/
def noBreakOfPrices (low rebound retest : ℚ) : Bool :=
  positionOfPrices low rebound retest && decide (low ≤ retest)

/-- 由同一段表给出主干比较窗，记录早、晚两段的端点差。 -/
def turnForcePair? (e : PathCase) : Option (ℚ × ℚ) := do
  let leave ← (steps e)[7]?
  let w ← DivGeometry.trendWindowOfDecomp? (turnStage e)
    (firstCenter e) (lastCenter e) leave.source
  let spec := amplitude.atWindow w
  let earlier ← evalForce spec (history e) .down .earlier
  let later ← evalForce spec (history e) .down .later
  some (earlier, later)

""" + source[end:]
source = source.replace("positionPrices?", "completedPairPrices?")
source = source.replace("    j d (lastCenter .lowerRetest)", "    turnForcePair? .lowerRetest = some (10, 5) ∧\n    j d (lastCenter .lowerRetest)")
source = source.replace("    (completedPairPrices? d j 10).any (fun (a, b, c) => noBreakOfPrices", "    (completedPairPrices? d j 10).any (fun (a, b, c) => positionOfPrices a b c) = true ∧\n    (completedPairPrices? d j 10).any (fun (a, b, c) => noBreakOfPrices")
second.write_text(source)
weak = root / "Separation/Fm82WeakSafety.lean"
weak.write_text(weak.read_text().replace("simp only [List.mem_cons, List.mem_singleton]", "simp only [List.mem_cons]"))

