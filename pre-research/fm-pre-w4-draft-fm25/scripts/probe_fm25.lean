import Chan.Defs.Signal.RhythmTimeline
import Chan.Defs.Dynamics.Divergence
import Chan.Defs.Level.NoCap
import Chan.Audit.Cases.Fm82BottomThirdSell

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Audit.Separation.Fm82ThirdPoints
open Chan.Audit.Separation.Fm82SecondBuy
open Chan.Audit.Cases.Fm82BottomThirdSell

namespace ProbeFm25

-- 1. 项 9: 阶段回跳 [0, 1, 0, 3, 2, 3, 0]
def p9Prices : List ℚ := [0, 1, 0, 3, 2, 3, 0]
def p9Steps : List (Seg ℚ) := legs p9Prices
def p9Center : Center ℚ := (Center.window? p9Steps 0 3).get (by decide +kernel)
def p9Stage : Decomposition ℚ := oneStage p9Steps p9Center 1 (by decide +kernel)

#eval (List.range 8).map (fun c => (c, match phaseAt p9Stage c with
  | none => "none"
  | some .transition => "transition"
  | some .oscillation => "oscillation"
  | some .departure => "departure"))

-- 2. 项 5 / 项 4: 同一段表上二买最强档与旧枢三买重合，及同分解 reorigin 后 thirdPoint 为假
def p5Prices : List ℚ := bottomPrices ++ [23, 20]
def p5Steps : List (Seg ℚ) := legs p5Prices
def p5First : Center ℚ := (Center.window? p5Steps 0 3).get (by decide +kernel)
def p5Last : Center ℚ := (Center.window? p5Steps 4 7).get (by decide +kernel)
def p5Fin : Finished p5Steps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [p5First, p5Last]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def p5New : Decomposition ℚ where
  depth := 1
  rule := sampleRule
  steps := p5Steps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg p5Steps[i.val]
      legal := by decide +kernel
      completed := [p5Fin]
      aligned := rfl
      centers := [p5First, p5Last]
      chronological := p5Fin.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => p5Steps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def p5Judge : StrengthJudge ℚ := divJudge amplitude .strict p5Prices
def p5OldCenter : Center ℚ := (Center.window? p5Steps 4 9).get (by decide +kernel)
def p5Old : Decomposition ℚ := oneStage p5Steps p5OldCenter 1 (by decide +kernel)
def p5NewOrigin0 : Decomposition ℚ := (p5New.reorigin? 0).get (by decide +kernel)

#eval ("p5_strongest", secondStrength? p5New p5Judge .up 10 == some .strongest)
#eval ("p5_isThirdBuy_old", isThirdBuy p5Old 10)
#eval ("p5_isThirdBuy_new", isThirdBuy p5New 10)
#eval ("p5_thirdPoint_new_origin0", thirdPoint p5NewOrigin0 .up 10)
#eval ("p5_lastCenter_thirdAt_8", p5Last.thirdAt .up p5Steps 8)
#eval ("p5_oldCenter_thirdAt_8", p5OldCenter.thirdAt .up p5Steps 8)
#eval ("p5_recent0_8_start", (p5New.recent 0 8).map Center.start)

-- 3. 项 10a: 同规则 noCapRule, 同深度 1, 同 origin=0, 同段表, 两合法分解在切点 7 的 isThirdSell 相反
def p10Prices : List ℚ := [12, 16, 12, 15, 8, 13, 6, 9]
def p10Steps : List (Seg ℚ) := legs p10Prices
def p10Z1 : Center ℚ := (Center.window? p10Steps 0 6).get (by decide +kernel)
def p10Z2 : Center ℚ := (Center.window? p10Steps 3 6).get (by decide +kernel)
def p10D1 : Decomposition ℚ := oneStage p10Steps p10Z1 1 (by decide +kernel)
def p10D2 : Decomposition ℚ := oneStage p10Steps p10Z2 1 (by decide +kernel)

#eval ("p10_same_rule_d1_thirdSell", isThirdSell p10D1 7)
#eval ("p10_same_rule_d2_thirdSell", isThirdSell p10D2 7)
#eval ("p10_fm82_newView_thirdSell_9", isThirdSell newView 9)

-- 4. 项 7: 完备性结构版反例（4段单枢盘整完成块）
def p7Prices : List ℚ := [10, 15, 11, 16, 13]
def p7Steps : List (Seg ℚ) := legs p7Prices
def p7Z : Center ℚ := (Center.window? p7Steps 0 4).get (by decide +kernel)
def p7Rule : BlockRule.{0} where
  rank _ xs _ i j := if decide (i = 0 ∧ j = 4 ∧ j ≤ xs.length) then some 0 else none
  confirmed _ xs _ i j := decide (i = 0 ∧ j = 4 ∧ j ≤ xs.length)
def p7Fin : Finished p7Steps where
  first := 0
  stop := 4
  bounded := by decide +kernel
  centers := [p7Z]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel
def p7Stage : Decomposition ℚ where
  depth := 1
  rule := p7Rule
  steps := p7Steps
  marks := [0, 4]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg p7Steps[i.val]
      legal := by decide +kernel
      completed := [p7Fin]
      aligned := rfl
      centers := [p7Z]
      chronological := p7Fin.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 0
      originBounded := by decide +kernel }
  closingDir? := fun i => p7Steps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def anySignalAt (d : Decomposition ℚ) (j : StrengthJudge ℚ) (cut : Nat) : Bool :=
  isFirstBuy d j cut || isFirstSell d j cut ||
  isSecondBuy d j cut || isSecondSell d j cut ||
  isThirdBuy d cut || isThirdSell d cut ||
  isPseudoThirdBuy d cut || isPseudoThirdSell d cut ||
  isOscillationBuy d cut || isOscillationSell d cut

def constTrueJudge : StrengthJudge ℚ := fun _ _ _ _ => true

#eval ("p7_classify", classifyTrend p7Fin == some .consolidation)
#eval ("p7_any_at_0_and_4_all_origins", (List.range 5).map fun o =>
  match p7Stage.reorigin? o with
  | some d => (o, anySignalAt d constTrueJudge 0, anySignalAt d constTrueJudge 4)
  | none => (o, true, true))

-- 5. 项 7 反例 B: 非背驰上涨趋势完成块（前连接幅度 4，末离开幅度 10）
def p7TrendPrices : List ℚ := [10, 14, 11, 15, 19, 17, 21, 18, 28]
def p7TrendSteps : List (Seg ℚ) := legs p7TrendPrices
def p7T1 : Center ℚ := (Center.window? p7TrendSteps 0 3).get (by decide +kernel)
def p7T2 : Center ℚ := (Center.window? p7TrendSteps 4 7).get (by decide +kernel)
def p7TFin : Finished p7TrendSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [p7T1, p7T2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel
def p7TStage : Decomposition ℚ where
  depth := 1
  rule := sampleRule
  steps := p7TrendSteps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg p7TrendSteps[i.val]
      legal := by decide +kernel
      completed := [p7TFin]
      aligned := rfl
      centers := [p7T1, p7T2]
      chronological := p7TFin.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => p7TrendSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h
def p7TJudge : StrengthJudge ℚ := divJudge amplitude .strict p7TrendPrices

#eval ("p7T_classify", classifyTrend p7TFin == some .uptrend)
#eval ("p7T_any_at_0_and_8_all_origins", (List.range 9).map fun o =>
  match p7TStage.reorigin? o with
  | some d => (o, anySignalAt d p7TJudge 0, anySignalAt d p7TJudge 8)
  | none => (o, true, true))

end ProbeFm25
