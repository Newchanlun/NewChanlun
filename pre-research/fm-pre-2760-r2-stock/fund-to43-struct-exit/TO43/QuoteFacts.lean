import TO43.Quantifier
namespace TO43
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

/-- 报价层的有限证明不运行分解搜索：给定同一个入场时标，逐个核原 K，
在入场与首次触线之间没有早一个合格报价。 -/
theorem touch_on_raw :
    (((tape.drop 1196).map (·.lo)).findIdx? (fun x => decide (0 < x ∧ x ≤ 19000))) = some 1006 := by
  decide +kernel

/-- 整条原行情的所有 K 确是正价、可由 60000 本金买一股的点 K。 -/
theorem tape_in_budget :
    tape.all (fun b => decide (0 < b.lo ∧ b.lo ≤ 60000 ∧ b.lo = b.hi)) = true := by
  decide +kernel
open ChanLab.Fin.FundPriceExit
/-- 原表上的合法报价，越界则无值。与逐前缀账使用同一个 Frame.quote。 -/
def atBar (n : Nat) : Option Quote := do
  guard (0 < n)
  let b ← tape[n-1]?
  return (⟨n,b,{}⟩ : Frame).quote

def recordedPurchase : Option Position := do
  let q ← atBar 1196
  return enter unitVenue name capital 1 q.px q

theorem open_and_first :
    (atBar 1196,atBar 2202,atBar 2203) =
      (some ⟨22152,1⟩,some ⟨19622,1⟩,some ⟨19000,1⟩) := by decide +kernel
theorem purchase_receipt :
    (recordedPurchase.map fun p =>
      (p.purchase.qty,p.purchase.account.cash,p.purchase.account.bought)) =
      some (1,37848,22152) := by decide +kernel

structure ClockBalances where
  sold : Nat
  price : ℚ
  remStruct : Nat
  cashStruct : ℚ
  receivedStruct : ℚ
  remPrice : Nat
  cashPrice : ℚ
  receivedPrice : ℚ
  deriving DecidableEq

/-- 强制用具名账户的同一张实买账。只检查已给时标的撮合与现金，
时标何以最早由结构逐前缀回放判定，不能由本定理倒推。 -/
def legsAtClocks : Option ClockBalances := do
  let p ← recordedPurchase
  let quotes := ((tape.drop 1196).take (2203-1196)).map (fun b => (⟨0,b,{}⟩ : Frame).quote)
  let stop := execute unitVenue p (some ⟨"sim:冻结GG价单/v1",p.name,19000,19000⟩) quotes
  let x ← atBar 2461
  let s := sale unitVenue p.purchase.account 0 x
  return ⟨s.qty,s.quote.px,s.account.shares,s.account.cash,s.account.received,
    stop.sales.book.shares,stop.sales.book.cash,stop.sales.book.received⟩

theorem same_entry_cash :
    legsAtClocks = some ⟨1,10310,0,48158,10310,0,56848,19000⟩ := by decide +kernel

end TO43
