# 触价后卖掉多少，才守住整仓亏损界？

买入两股，每股 110 元，事前给同一重的风险委托设触发价 100、卖限价 0。报价从 102 到 100 再到 90。若触及时只分到一股，原卖单会继续挂着：先卖一股得 100，再卖一股得 90，整仓毛亏 30 元，超过 20 元的界。同样的逐拍价格，若首触能卖两股，毛亏就只有 20 元。

用一个公开入口读这两笔模拟账。每行依次是报价、分给本单的量、实成股数、余股与末现金：

```lean
import ChanLab.Refuted.Fin.FundPriceExit
open ChanLab.Fin.FundPriceExit ChanLab.Fin.FundPriceExit.Controls

example : lines (run 2 0 (noGap 1)) = [(100,1,1,1,100),(90,2,1,0,190)] :=
  thin_actual.2.1
```

**先核账，再判界。** 固定实际以每股 p 买入的 N > 0 股及 0 < G < p。退出期间不再买入、注资或提取。只有同名事前许可遇到第一个正价且不高于 G 的报价才发卖单；触发无须成交量。`receipt_at_first` 将原许可、首触下标与 [FundFills 的原 settle](../FundFills.lean) 串在一起。此后沿用一张原限价单，按[原撮合](../StockVoices/Allocation.lean)把每片实成量过账。

- `kept_iff`：整仓已实现毛亏 ≤ N(p−G)，当且仅当实卖 N 股且毛卖款 ≥ NG。未清仓时 `realized?` 返回 `none`，不按尾价折现。已卖清时，每片成交价均 ≥ G 足以守界，但并非必要：两股分别卖在 110、90 也能守 G=100。
- `kept_cash_iff`：从原账取卖出期间净现金增加额，加回同期实扣卖费，就是毛回款。`net_loss_at_close` 从这次开仓的本金算起：卖清后的含费亏损等于毛亏加全部实扣买卖费。
- `next_quote_on_path`：同一已执行前缀已收 A 元，尚余 r > 0 股。**若下一片实卖清 r 股，守界当且仅当 x ≥ (NG−A)/r。** 卖清还须报价为正且跨原卖限价、配额足、余股合整手、现金与本片毛款足以付费。若已收足 NG，右式可以为零，而零价拒收。
- `locked_depth_iff`：在一股一手、零费、买后账有效且原卖限价就是 G 时，自首触起，正价且 ≥ G 的报价分给本重的量累计 ≥ N，恰好等价于卖清守界。`guaranteed_locked_iff` 对给定可行后市集逐条应用这项门槛：事前固定同一许可，非空集合中**每条**路径都须过门。

[两种越界的原账](Controls.lean)还包括跳空：实买一股 110，开 90 时无量，92 才实卖，毛亏 18 而不是 10。把卖限价改为 100，这条路径就留仓，并非按 100 成交。

[独审对照](../../../../ChanLabTools/FundPriceExitCases.lean)改用卖出每手两股、每个正量片收费 3 元：申买六股、实买四股。两拍同报 100，配额 1+3 只卖掉两股；2+2 才卖清，毛亏 40 元，含费亏 49 元。另一路径以 200 卖两股已收足 400；余两股的下界为零，零卖限价与足额配额下任意正有理价都能卖清守界，零价却不能成交。因此守界下界未必是最低可成交价。

科研来源：[Fund G11 / TO4-1、2 冻结稿](https://github.com/Newchanlun/NewChanlun/tree/ba0c8848ad5116c7883c8e663430ef7d478f0318/pre-research/fm-pre-2760-r2-stock/fund-g11-price-exit) · [非作者独审及其尾片下界说明](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7613720637)。G 来自本次模拟授权，与缠论结构卖点分开。
