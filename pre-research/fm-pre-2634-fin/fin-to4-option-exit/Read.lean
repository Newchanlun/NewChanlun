import TO4.TwoLoss
open TO4 TO4.Paths ChanLab.Fin.ExpiryRenewal

def printRow (name : String) (time : Nat) (spot : ℚ)
    (sb : FundFills.Book) (ob : Book) (heldCash : ℚ) : IO Unit :=
  IO.println (String.intercalate "\t" [name,toString time,toString spot,toString sb.qtyBought,
    toString sb.qtySold,toString sb.shares,toString sb.bought,toString sb.received,toString sb.fees,
    toString (FundFills.cf sb),toString ob.oldN,toString ob.bought,toString ob.received,
    toString ob.fees,toString (ob.cash-heldCash),toString ob.netCost])

def main : IO Unit := do
  IO.println "path\tt\tspot\tstock_bought_qty\tstock_sold_qty\tstock_left\tstock_paid_gross\tstock_gross_exit\tstock_fees\tstock_loss\toption_left\toption_paid_gross\toption_gross_exit\toption_fees\toption_net_exit\toption_loss"
  for (name,w) in [("D",d),("U",Exit.early true),("DD",dd),("DU",du),("UD",Exit.terminal true false),("UU",uu)] do
    printRow name w.time w.spot (sharesOut w) (optionOut w).2.b bought.2.b.cash
  printRow "DD+fee" dd.time dd.spot (sharesOut dd) (optionOut dd 1).2.b bought.2.b.cash
  for (name,u) in [("B:DD",false),("B:DU",true)] do
    printRow name 2 (TwoLoss.spot u) (TwoLoss.sb u) (TwoLoss.ob u).2.b TwoLoss.held.2.b.cash
