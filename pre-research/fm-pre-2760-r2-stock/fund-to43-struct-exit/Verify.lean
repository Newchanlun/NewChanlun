import TO43.Experiment
open TO43 ChanLab.Fin.FundPriceExit
def main : IO Unit := do
  let out ← IO.getStdout
  let some v := compare tape (some structPermit) | throw (IO.userError "没有一份含首触对照与首次正式三卖的闭合回执")
  let e := v.entry
  let s := v.exit
  let px := e.pos.purchase.quote.px
  let g : ℚ := e.sig.gg
  let x := s.trade.quote.px
  out.putStrLn s!"输入：合成原点 K {tape.length} 根；读取到 {s.n} 首次结构退出。"
  out.putStrLn s!"正式三买：拍 {e.n}，cut={e.sig.cut}，原枢 [{e.sig.key.a},{e.sig.key.b}) 核=[{e.sig.zd},{e.sig.zg}]，冻结 zZone.GG={e.sig.gg}，全 cover 高={e.sig.outer}。"
  out.putStrLn s!"买账：{e.pos.name}，{e.pos.purchase.qty} 股 @ {px}；现金 {e.pos.purchase.account.cash}。"
  out.putStrLn s!"首触：拍 {v.trigger.n}，前报 {v.prevPx}，点K开=低=高={v.trigger.bar.lo}，本重获配 {v.trigger.quote.depth}，三卖? {v.trigger.read.sellKey.isSome}。"
  out.putStrLn s!"价单对照：实际毛回款 {v.price.sales.book.received}，现金 {v.price.sales.book.cash}，余股 {v.price.sales.book.shares}，损失 {realized? v.price}。"
  out.putStrLn s!"正式三卖：拍 {s.n}，cut={s.sig.cut}，所破枢 [{s.sig.key.a},{s.sig.key.b}) 核=[{s.sig.zd},{s.sig.zg}]，marks={v.exitFrame.read.marks}，原买枢仍列 {v.exitFrame.read.listed.contains e.sig.key}。"
  out.putStrLn s!"结构卖账：{s.permission.ref}；实卖 {s.trade.qty} 股 @ {x}，回款 {s.trade.account.received}，现金 {s.trade.account.cash}，余股 {s.trade.account.shares}；毛亏 {structLoss e s}，价界 {px-g}，超出 {g-x}。"
  out.putStrLn s!"入场后、退出前扫描 {v.afterBuyBeforeExit} 拍，首触早于三卖 {s.n-v.trigger.n} 拍。"
  unless validCounter v do throw (IO.userError "收盘、价量、早晚、具名授权或冻结旧枢检查未通过")
  out.putStrLn "同市场双账断言通过。"
#print axioms TO43.advance_source
#print axioms TO43.event_source
#print axioms TO43.structural_source
#print axioms TO43.single_share_test
