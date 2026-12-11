import Criterion
namespace Switch
open Joint FundFills
attribute [local irreducible] paths Joint.history hist
def prices (q : Nat) : Quotes := fun s=>quote (.single s) (q-1)
-- 给定甲/丁买卖各自的毛量；乙丙本次无人下单。
def depths (aBuy aSell dBuy dSell : Nat) : Liquidity
  | .a=>cap aBuy aSell | .d=>cap dBuy dSell | _=>cap 0 0
def ample := depths 2 2 2 2

private theorem fromA (h : History) (b : Pair Book) (path : paths h=[.a]) :
    Verify.fromScreen h (.a,b)=dispatch rhythm h .a b := by
  calc
    _ = Verify.picked h (.a,b) [.a] := congrArg (Verify.picked h (.a,b)) path
    _ = _ := by unfold rhythm;rfl

attribute [local irreducible] Verify.fromScreen dispatch rhythm
theorem fromFirst (c : ℚ) :
    Verify.fromScreen (hist 1104) (.a,initial false c)=some (.rejectLotUseStock,carried .addFast c) := by
  have px : (history false 1104 (.single .a)).getLast?=some 142 :=
    (lastQuote false _ 1103).trans (congrArg some (quote1 false))
  have eq:=dispatchWhen rhythm (history false 1104) .a (initial false c) (onlyPath false) px
    (rhythmAt false (initial false c))
  have funds : initial false c=seed c 100 := congrArg (seed c) (quote0 false)
  rw [funds] at eq
  calc
    _ = Verify.fromScreen (history false 1104) (.a,initial false c) :=
      congrArg (fun h=>Verify.fromScreen h (.a,initial false c)) (oldHist 1104 (by decide))
    _ = dispatch rhythm (history false 1104) .a (initial false c) := fromA _ _ (onlyPath false)
    _ = _ := by rw [funds,eq];rfl

#print axioms fromFirst
end Switch
