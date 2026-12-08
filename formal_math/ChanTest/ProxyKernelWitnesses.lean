module

public import Chan.Proxy.Macd

@[expose] public section

namespace ChanTest.ProxyKernelWitnesses

open Chan.Proxy

/-- 把有限表读成序列，表外取零。 -/
def seqOf (l : List ℚ) : ℕ → ℚ := fun t => l.getD t 0

/-! ## 红柱和与带号和给出相反的强弱次序 -/

def barsA : ℕ → ℚ := seqOf [3, -5, 3]

def barsB : ℕ → ℚ := seqOf [2, 0, 2]

theorem red_sum_vs_signed_sum_opposite :
    [posSum barsA 0 2, posSum barsB 0 2, signedSum barsA 0 2, signedSum barsB 0 2] =
      [6, 4, 1, 4] := by
  decide +kernel

/-! ## 四种变差在一条具体路径上的读数 -/

def pathX : ℕ → ℚ := seqOf [0, 3, 1, 4, 4, 2]

theorem variations_on_pathX :
    [posVar pathX 0 5, negVar pathX 0 5, totalVar pathX 0 5, endpointDiff pathX 0 5] =
      [6, 4, 10, 2] := by
  decide +kernel

/-! ## 小参数 MACD：柱高等于信号周期减一乘以 DEA 的增量 -/

def smallMacd : MacdParams := MacdParams.firstValue 1 3 3 (by decide)

def pathY : ℕ → ℚ := seqOf [10, 14, 12, 18]

theorem small_macd_hist_is_scaled_dea_step :
    (List.range 3).map (fun t => (macdSeq smallMacd pathY (t + 1)).hist) =
      (List.range 3).map (fun t =>
        2 * ((macdSeq smallMacd pathY (t + 1)).dea - (macdSeq smallMacd pathY t).dea)) := by
  decide +kernel

end ChanTest.ProxyKernelWitnesses
