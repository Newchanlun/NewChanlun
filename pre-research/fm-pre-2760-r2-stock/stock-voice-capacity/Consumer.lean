import Reader
import Examples
namespace StockVoices.Downstream
open FundFills Cases

def compact {ι : Type} (rows : Option (List (ι × Nat × Book))) :=
  rows.map (List.map fun r => (r.1,r.2.1,r.2.2.shares,r.2.2.cash,r.2.2.fees))

/-- 当一股深度指定给乙，真正返回甲、乙各自的原账户投影。错报旧仓归属不通过。 -/
theorem allocation_receipt :
    compact (one.named? both (buyDepth 1) (mask true)) =
      some [(false,0,0,15,0),(true,1,1,0,5)] ∧
    compact (one.named? both (buyDepth 1) (fun _ => 1)) = none ∧
    compact (one.named? [true,true] (buyDepth 2) (fun _ => 1)) = none := by decide +kernel

def hundred : Venue := {v5 with buyLot := 100, sellLot := 100, buyLot_pos := by decide, sellLot_pos := by decide}
def large : Desk Bool := ⟨hundred,fun _ => fresh 1005,fun _ => buy 100 10,fun _ => 10⟩

/-- 原版门检整手而非只检总量；按声部分两片，各付5元。 -/
theorem two_lots :
    (large.named? both (buyDepth 200) (fun _ => 100)).isSome = true ∧
    (large.named? both (buyDepth 200) (fun i => if i then 99 else 100)).isSome = false ∧
    compact (large.named? both (buyDepth 200) (fun _ => 100)) =
      some [(false,100,100,0,5),(true,100,100,0,5)] := by decide +kernel

/-- 优先撮合覆盖的是当前深度下最大的可行数，不意味着某合法大单的每个较小片亦合法。
  零现金、两股票、每片费用5元：卖2股@3可成，单卖1股@3反须贴2元。 -/
def donor : Book := post v5 (fresh 25) .buy 10 2
def feeHole : Desk Unit := ⟨v5,fun _ => donor,fun _ => sell 2 3,fun _ => 3⟩
theorem fee_nonconvex :
    (feeHole.named? [()] (fun _ => 2) (fun _ => 0)).isSome = true ∧
    (feeHole.named? [()] (fun _ => 2) (fun _ => 1)).isSome = false ∧
    feeHole.priority [()] (fun _ => 1) = [0] := by decide +kernel

def readCases :=
  (compact (two.named? both (buyDepth 2) (fun _ => 1)),
   two.priority both (buyDepth 2),
   (pair 0).actual 1,
   (nextFill (mask true) false,nextFill (mask true) true))
#eval readCases
#print axioms StockVoices.settle_book
#print axioms StockVoices.joint_iff
#print axioms StockVoices.target_test
#print axioms StockVoices.named_iff
#print axioms StockVoices.allocated_reads
#print axioms StockVoices.total_shares
#print axioms StockVoices.each_valid
#print axioms StockVoices.fees_by_ticket
#print axioms StockVoices.priority_full_iff
#print axioms StockVoices.priority_iff
#print axioms StockVoices.first_is_max
#print axioms StockVoices.split_iff
#print axioms StockVoices.cross_final
#print axioms StockVoices.zero_is_external
#print axioms StockVoices.netNecessary
#print axioms StockVoices.net_sufficient
#print axioms StockVoices.internal_cash_conserved
#print axioms StockVoices.internal_shares_conserved
#print axioms StockVoices.external_fees
#print axioms StockVoices.Cases.pathwise
#print axioms StockVoices.Cases.not_online
#print axioms allocation_receipt
#print axioms two_lots
#print axioms fee_nonconvex
end StockVoices.Downstream
