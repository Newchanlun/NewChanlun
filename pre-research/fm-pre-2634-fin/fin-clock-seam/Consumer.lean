module
import ClockSeam.Raw
import ClockSeam.Market

open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.GreeksTwoRows ClockSeam

-- 本例的原标的、两张近月和远月在同一全支撑市场，不是各取一套情景。
example {W : Time → Leaf → ℝ} (h : Financed 3 5 W) (h₀ : W 0 none = 0)
    (hn : ∀ w, 0 ≤ W 81 w) : ¬ ∃ w, 0 < W 81 w := expandedNoArb h h₀ hn

-- 固定曲面条件下的 S 单调，和沿交易日期的时序是两个对象。
example (τ σ : ℝ) : StrictMono (fun s => surface.price s τ σ) :=
  ChanLab.Signal.OptionGreeks.greeks_call_strictMono_fixed surface τ σ

#check exactGap
#check rise_iff
#check tie_iff
#check safeRise
#check sameWindow
#check windowReceipts
#check firstBreak
#check observedAtom
#print axioms expandedNoArb
#print axioms sameWindow
#print axioms windowReceipts
#print axioms rawWeakens
#print axioms farDoesNotWeaken
#print axioms firstBreak
#print axioms atomMass
