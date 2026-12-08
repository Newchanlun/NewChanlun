module

public import Chan.Proofs.ProxyKernel
public import ChanTest.ProxyKernelWitnesses

public section

namespace ChanTest.ProxyKernelWitnesses

open Chan.Proxy
open Chan.Proofs.ProxyKernel (fineA fineB)

/-- 两条同奇数收盘的细价路径，在时刻三给出不同倍柱；对应粗价在时刻一的倍柱均为零。 -/
theorem fine_macd_hist_separates :
    (macdSeq smallMacd fineA 3).hist = 0 ∧
    (macdSeq smallMacd fineB 3).hist = -1 / 2 ∧
    (macdSeq smallMacd (fun k => fineA (2*k+1)) 1).hist = 0 ∧
    (macdSeq smallMacd (fun k => fineB (2*k+1)) 1).hist = 0 := by
  decide +kernel

/-- 两条价格路径先经 MACD 生成倍柱，闭窗红柱和与带号和给出相反的严格次序。 -/
theorem price_red_sum_vs_signed_sum_opposite :
    let a := fun k => (macdSeq smallMacd (seqOf [0, 2, 0, -2]) k).hist
    let b := fun k => (macdSeq smallMacd (seqOf [0, 0, 0, 1]) k).hist
    [posSum a 1 3, posSum b 1 3, signedSum a 1 3, signedSum b 1 3] = [1, 1/2, -5/4, 1/2] ∧
    posSum b 1 3 < posSum a 1 3 ∧ signedSum a 1 3 < signedSum b 1 3 := by
  decide +kernel

end ChanTest.ProxyKernelWitnesses
