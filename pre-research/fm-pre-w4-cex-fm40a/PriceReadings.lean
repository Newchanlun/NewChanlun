module
public import Chan.Proxy.Macd
@[expose] public section
open Chan.Proxy
namespace FM40aReadings
def m := MacdParams.firstValue 1 3 3 (by decide)
def bars (p : ℕ → ℚ) (t : ℕ) := (macdSeq m p t).hist
def price (xs : List ℚ) (t : ℕ) := xs.getD t 0
-- 两条细路径奇数收盘同为零；同一三元参数，细倍柱在时刻3确实可分。
example : bars (price [0,0,0,0]) 3 = 0 ∧ bars (price [0,0,1,0]) 3 = -1/2 := by decide +kernel
-- 原判例从柱列出发；另用真实 MACD 价格输入检查“次序相反”的更强读法。
example :
    let a := bars (price [0,2,0,-2])
    let b := bars (price [0,0,0,1])
    [posSum a 1 3, posSum b 1 3, signedSum a 1 3, signedSum b 1 3] = [1,1/2,-5/4,1/2] := by decide +kernel
end FM40aReadings
