import Outcomes

open FinClockResult FinClockFrame FinClockMarket ChanLab.Fin.FiniteCallMarket
open Chan.Defs.Dynamics

-- 零利率现金、正股与同 K 的两个到期日同受一个全支撑测度约束。
example {W : Time → Leaf → ℝ} (h : ClockSeam.Financed 7 81 W) (h₀ : W 0 none = 0)
    (hn : ∀ v, 0 ≤ W 81 v) : ¬ ∃ v, 0 < W 81 v := ClockSeam.expandedNoArb h h₀ hn

-- 从实际条件均值消费逐拍分解与判定，而非向正式查询填入布尔证书。
#check sameSourceFlip
#check onlineAtFive
#check confirmationAtSix
#check nextQuote
#print axioms sameSourceFlip
#print axioms confirmationAtSix
#print axioms firstAvailable
#print axioms blockClock
#print axioms FinClockMarket.rawShort
#print axioms FinClockInfo.rawLong
#print axioms FinClockMarket.atomMass
#eval diag (A.take 6)
#eval diag (L.take 6)
#eval label (A.take 6) .strict
#eval label (L.take 6) .strict
#eval confirm (A.take 6) (A.drop 6)
#eval confirm (L.take 6) (L.drop 6)
