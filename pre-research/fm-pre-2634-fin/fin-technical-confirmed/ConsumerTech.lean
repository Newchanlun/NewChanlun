import TechCases
open FinTechnical FinTechnical.Cases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Dynamics
open FinClockFrame (rule)
example (raw : List (Bar ℚ)) (h : List ℚ) (sameClock : raw.length=h.length)
    (f : DivFrame rule 0 h) (stageIs : stage? (steps raw)=some f.stage)
    (since : Nat) (side : Dir) : DivGeometry.trendWindow? f since side=none :=
  noWindowOfStage sameClock stageIs since side
example (h₁ h₂ : List ℚ) (s : Nat) (d : Dir) (spec : ForceSpec) (m : ForceCompareMode) :
    TrendDiv rule analysis 0 s h₁ d spec m=TrendDiv rule analysis 0 s h₂ d spec m :=
  noExpiryFlip .. 
#guard bill quotes 0 .down == some ⟨[0],some 112,[(0,4,151,158,150,160),(5,8,128,130,116,149)],
    true,(52,64,148,149),(100,125,116,1601/16),(false,true,true,false)⟩
#guard (frame? inside).isSome && (fromRaw inside).2 == [
  (0,3,"noGap",1,13,9,4,4,9),(3,5,"noGap",13,33,4,11,4,12),
  (8,5,"noGap",33,53,11,2,1,11),(13,3,"open",53,65,2,8,2,8)]
#print axioms FinTechnical.rawShape
#print axioms FinTechnical.rawSeen
#print axioms FinTechnical.noWindowOfStage
#print axioms FinTechnical.neverTrend
#print axioms FinTechnical.noExpiryFlip
