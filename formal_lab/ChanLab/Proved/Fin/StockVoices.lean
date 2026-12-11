module

public import ChanLab.Proved.Fin.StockVoices.Priority
public import ChanLab.Proved.Fin.StockVoices.Crossing

/-! # 同一股、同一拍，按实际成交读每重的钱和股
用 `desk.named? names depth target` 请求各重的目标仓。每本账单独承担自己的费用，
买卖各占各侧深度；成功按名字返回实成量和整本末账。`none` 表示目标不能同时达到，
不表示排队时每张单都零成。要按先后吃尽余量，用 `desk.priority names depth`，每个名字只传一次。

若另获同价内部交割授权，用 `pair.execute? x` 试内配 x 股。只有 `some r` 可读作最终账：
`r.internalQty` 是内部股数，`r.marketBuy`、`r.marketSell` 是实际外片，`r.buyer`、`r.seller`
是两本末账。`none` 只拒绝这个 x。内部、外买、外卖共用一个价格；异价外单用前一入口。
见证可单独导入 `ChanLab.Proved.Fin.StockVoices.Controls`。 -/

@[expose] public section

namespace ChanLab.Fin.StockVoices

open FundFills

instance (a : Pair) (x : Nat) : Decidable (a.crossOK x) := by unfold Pair.crossOK; infer_instance
instance (a : Pair) (x : Nat) : Decidable (a.success x) := by unfold Pair.success; infer_instance

/-- 三种数量都以股计；两本账沿用单重 Book（含历史累计），而非市场回报。 -/
structure Receipt where
  (internalQty marketBuy marketSell : Nat)
  (buyer seller : Book)
  deriving DecidableEq, Repr

/-- 先验内部交割，再用交割后的两本账撮合余单。任一腿不全成则不签发最终账。 -/
def Pair.execute? (a : Pair) (x : Nat) : Option Receipt := do
  guard (a.crossOK x)
  let (b, s) := a.actual x
  guard (b = a.buyTarget - x ∧ s = a.sellTarget - x)
  return ⟨x, b, s, post a.venue (a.ib x) .buy a.price b, post a.venue (a.isell x) .sell a.price s⟩

/-- 充要合同把成功守卫、两条实际外片与返回的逐重原账绑定在同一回执。 -/
theorem receipt_iff (a : Pair) (x : Nat) (r : Receipt) :
    a.execute? x = some r ↔ a.success x ∧
      r = ⟨x, (a.actual x).1, (a.actual x).2, a.trialBuyer x, a.trialSeller x⟩ := by
  unfold Pair.execute? Pair.success Pair.trialBuyer Pair.trialSeller
  cases h : a.actual x with
  | mk b s =>
    by_cases hi : a.crossOK x <;> by_cases hm : b = a.buyTarget - x ∧ s = a.sellTarget - x <;>
      simp [guard, hi, hm, eq_comm, Prod.mk.injEq, and_comm] at *

/-- 有效旧账得到有效末账；内部量不能冒充外部实成，三种股数合起来才到达两侧目标。 -/
theorem receipt_accounts {a : Pair} {x : Nat} {r : Receipt} (hr : a.execute? x = some r)
    (hb : Valid a.buyer) (hs : Valid a.seller) :
    Valid r.buyer ∧ Valid r.seller ∧
    r.buyer.shares = a.buyer.shares + a.buyTarget ∧
    r.seller.shares = a.seller.shares - a.sellTarget ∧
    r.internalQty + r.marketBuy = a.buyTarget ∧ r.internalQty + r.marketSell = a.sellTarget ∧
    r.marketBuy ≤ a.buyDepth ∧ r.marketSell ≤ a.sellDepth := by
  obtain ⟨h, rfl⟩ := (receipt_iff ..).mp hr
  obtain ⟨v, w, b, s⟩ := cross_final a x h hb hs
  exact ⟨v, w, b, s, not_market_volume a x h⟩

end ChanLab.Fin.StockVoices
