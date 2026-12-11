import Pricing
open NewClockTree

/-- 主路径的整张账：原股和两张公平条件价以元计，观察列以分计。第 15 拍作判定。 -/
def emitPrices : IO Unit := do
  IO.println "t,stock_yuan,near_fair_yuan,far_fair_yuan,near_cents,far_cents"
  for t in (List.finRange 19) do
    let n := call width 17 t 18
    let f := call width 18 t 18
    IO.println s!"{t.val},{stock width t 18},{n},{f},{quote n},{quote f}"
#eval emitPrices
