module

public import Chan.Proofs.ProxyKernel
public import ChanTest.ProxyKernelWitnesses

public section

namespace ChanTest.ProxyKernelWitnesses

open Chan.Proxy
open Chan.Proofs.ProxyKernel (fineA fineB)

/-- 用 `smallMacd` 计算 `fineA` 与 `fineB`：两条细价路径的奇数时刻取价相同，时刻 3 的倍柱分别为 0 和 −1/2；按奇数时刻取价得到的两条粗价路径在时刻 1 的倍柱均为 0。 -/
theorem fine_macd_hist_separates :
    (macdSeq smallMacd fineA 3).hist = 0 ∧
    (macdSeq smallMacd fineB 3).hist = -1 / 2 ∧
    (macdSeq smallMacd (fun k => fineA (2*k+1)) 1).hist = 0 ∧
    (macdSeq smallMacd (fun k => fineB (2*k+1)) 1).hist = 0 := by
  decide +kernel

/-- 价格 `[0,2,0,-2]` 和 `[0,0,0,1]` 经 `smallMacd` 生成倍柱后，在闭窗 `[1,3]` 内，前一路径的红柱和较大，带号和较小。 -/
theorem price_red_sum_vs_signed_sum_opposite :
    let a := fun k => (macdSeq smallMacd (seqOf [0, 2, 0, -2]) k).hist
    let b := fun k => (macdSeq smallMacd (seqOf [0, 0, 0, 1]) k).hist
    [posSum a 1 3, posSum b 1 3, signedSum a 1 3, signedSum b 1 3] = [1, 1/2, -5/4, 1/2] ∧
    posSum b 1 3 < posSum a 1 3 ∧ signedSum a 1 3 < signedSum b 1 3 := by
  decide +kernel

end ChanTest.ProxyKernelWitnesses
