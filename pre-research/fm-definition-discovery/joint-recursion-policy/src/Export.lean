import Policies
namespace Joint
def priceRow (branch : String) (z : Bool) (j : Nat) : String :=
  let p (n : Node) := toString (tape z n j)
  String.intercalate "\t" [branch,toString (j+1),p .root,p (.group .west),p (.group .east),
    p (.single .a),p (.single .b),p (.single .c),p (.single .d)]
def outputPrices : String :=
  String.intercalate "\n" (["branch\tquote_no\tindex\twest\teast\ta\tb\tc\td"] ++
    (List.range 1104).map (priceRow "common" false) ++ [priceRow "up" true 1104,priceRow "down" false 1104]) ++ "\n"
def bookRow (label name : String) (s : FundFills.State) : String :=
  let b:=s.book
  let o:=match s.live with | none=>"—" | some t=>s!"{repr t.side}:{t.left}@{t.limit}"
  String.intercalate "\t" [label,name,toString b.principal,toString b.cash,toString b.shares,toString b.bought,
    toString b.received,toString b.fees,toString b.qtyBought,toString b.qtySold,toString s.opened,toString s.returned,o]
def audit (label : String) (s : Pair FundFills.State) := [bookRow label "快" s.fast,bookRow label "慢" s.slow]
def report : String :=
  let a : Node :=.single .a; let enterP:=tape false a 1103
  let x:=seed 142 (tape false a 0)
  let u:=tape true a 1104;let d:=tape false a 1104
  let old:=entry .addFast x enterP;let opp:=entry .trimFast x enterP
  let poor:=entry .addFast (seed 2 (tape false a 0)) enterP
  String.intercalate "\n" (["阶段\t账\t本金\t现金\t股数\t累计买额\t累计卖额\t费用\t累计买股\t累计卖股\t本回合开量\t已回量\t未成"] ++
    audit "第1笔底仓成交后/新回合前" ⟨FundFills.beginRound x.fast .buy,FundFills.beginRound x.slow .sell⟩ ++
    audit "1104 先加快" old ++ audit "1105 上支 回" (unwind old u) ++ audit "1105 下支 回" (unwind old d) ++
    audit "1104 先减快" opp ++ audit "1105 下支 回（另一首单）" (unwind opp d) ++
    audit "备付2：1105 上支" (unwind poor u) ++ audit "备付2：1105 下支" (unwind poor d)) ++ "\n"
end Joint
def main (args : List String) : IO Unit := do
  match args with
  | [prices,books] => IO.FS.writeFile prices Joint.outputPrices;IO.FS.writeFile books Joint.report
  | _ => throw (IO.userError "须给出两个输出文件：行情、账本")
