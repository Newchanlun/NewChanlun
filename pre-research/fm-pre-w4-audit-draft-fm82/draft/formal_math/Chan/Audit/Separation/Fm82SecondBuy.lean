module

public import Chan.Audit.Separation.Fm82ThirdPoints
public import Chan.Defs.Dynamics.Divergence

/-!
# FM-82：B-10 二买的位置定义与不破前低条件

共享底背驰行情由价格折线生成段表。已完成趋势由同一段表的两窗口认证，
力度取严格的端点差，不以常真回调代替。这里构造分解的局部账本，不声称它来自规范塔。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm82SecondBuy

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Audit.Separation.Fm82ThirdPoints

inductive PathCase where
  | lowerRetest | higherRetest | atBuy | equalExit

def bottomPrices : List ℚ := [20, 26, 22, 28, 18, 20, 16, 19, 14]

def history : PathCase → List ℚ
  | .lowerRetest => bottomPrices ++ [17, 13]
  | .higherRetest => bottomPrices ++ [17, 15]
  | .atBuy => bottomPrices
  | .equalExit => bottomPrices ++ [12, 14, 11]

def steps (e : PathCase) : List (Seg ℚ) := legs (history e)

def firstCenter (e : PathCase) : Center ℚ :=
  (Center.window? (steps e) 0 3).get (by cases e <;> decide +kernel)

def lastCenter (e : PathCase) : Center ℚ :=
  (Center.window? (steps e) 4 7).get (by cases e <;> decide +kernel)

/-- 构造用块判据：两个相隔的三段枢严格依次升降，末枢后有越边界的有向终点。
判据对段表计算，不把指定切点或信号当作输入。 -/
def pairedTurn {P : Type} [LinearOrder P] (xs : List (Seg P)) (i j : Nat) : Bool :=
  decide (i + 8 ≤ j ∧ j ≤ xs.length) &&
    match Center.window? xs (j - 4) (j - 1), xs[j - 1]? with
    | some last, some leave =>
      (List.range (j - 7 - i)).any fun n =>
        match Center.window? xs (i + n) (i + n + 3) with
        | some first =>
          first.stop < last.start &&
            ((decide (gapDown first.zZone.hull last.zZone.hull) &&
                leave.dir == .down && firstExit last .down leave.exit) ||
              (decide (gapUp first.zZone.hull last.zZone.hull) &&
                leave.dir == .up && firstExit last .up leave.exit))
        | none => false
    | _, _ => false

/-- 只用来给本样本的局部完成块附上可计算的合法性检查。 -/
def sampleRule : BlockRule.{0} where
  rank _ xs _ i j := if pairedTurn xs i j then some 0 else none
  confirmed _ xs _ i j := pairedTurn xs i j

def finished (e : PathCase) : Finished (steps e) where
  first := 0
  stop := 8
  bounded := by cases e <;> decide +kernel
  centers := [firstCenter e, lastCenter e]
  inside := by cases e <;> decide +kernel
  ordered := by cases e <;> decide +kernel
  accounted := by cases e <;> decide +kernel

/-- 同一段表的转折观察账；旧趋势在切点 8 完成，切点 8 同时是新观察起点。 -/
def turnStage (e : PathCase) : Decomposition ℚ where
  depth := 1
  rule := sampleRule
  steps := steps e
  marks := [0, 8]
  ledger :=
    { validMarks := by cases e <;> decide +kernel
      price := fun i => DirectedEndpoints.fromSeg (steps e)[i.val]
      legal := by cases e <;> decide +kernel
      completed := [finished e]
      aligned := rfl
      centers := [firstCenter e, lastCenter e]
      chronological := (finished e).ordered
      actual := by cases e <;> decide +kernel
      respectsCuts := by cases e <;> decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        cases e <;> decide +kernel
      origin := 8
      originBounded := by cases e <;> decide +kernel }
  closingDir? := fun i => (steps e)[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def amplitude : ForceRecipe := ⟨⟨fun _ p => p⟩, .endpointDiff, .interiorOnly⟩
def judge (e : PathCase) : StrengthJudge ℚ := divJudge amplitude .strict (history e)

/-- 主干二买已判真之后，读取锚定一买末价、反弹末价、回试末价。 -/
def positionPrices? (d : Decomposition ℚ) (j : StrengthJudge ℚ) (cut : Nat) :
    Option (ℚ × ℚ × ℚ) := do
  if !isSecondBuy d j cut then none else
    let (_, low) ← d.prices? (cut - 3)
    let (_, rebound) ← d.prices? (cut - 2)
    let (_, retest) ← d.prices? (cut - 1)
    some (low, rebound, retest)

/-- 版本一对已完成的上、下回试另设不破一买价的门；此处不读均线语境。 -/
def noBreakOfPrices (low rebound retest : ℚ) : Bool :=
  decide (low < rebound ∧ low ≤ retest ∧ retest < rebound)

/-- B-10 附录第 5 条：前枢后连接 28 到 18，末枢后离开 19 到 14，
在指定端点差配方下真背驰。一买价 14，反弹至 17，回试至 13；
切点 10 报版本四的弱二买，而版本一的不破低条件不成立。 -/
theorem v4WeakButV1Rejects :
    let d := turnStage .lowerRetest
    let j := judge .lowerRetest
    classifyTrend (finished .lowerRetest) = some .downtrend ∧
    j d (lastCenter .lowerRetest) 3 7 = true ∧
    isFirstBuy d j 8 = true ∧
    phaseAt d 10 = some .transition ∧
    secondStrength? d j .up 10 = some .weak ∧
    positionPrices? d j 10 = some (14, 17, 13) ∧
    (positionPrices? d j 10).any (fun (a, b, c) => noBreakOfPrices a b c) = false := by
  decide +kernel

/-- B-10 控制组：只将回试终价从 13 换成 15，版本四报次强，
版本一的不破低条件也通过。 -/
theorem bothPassWhenLowHolds :
    let d := turnStage .higherRetest
    let j := judge .higherRetest
    secondStrength? d j .up 10 = some .intermediate ∧
    positionPrices? d j 10 = some (14, 17, 15) ∧
    (positionPrices? d j 10).any (fun (a, b, c) => noBreakOfPrices a b c) = true := by
  decide +kernel

end Chan.Audit.Separation.Fm82SecondBuy

